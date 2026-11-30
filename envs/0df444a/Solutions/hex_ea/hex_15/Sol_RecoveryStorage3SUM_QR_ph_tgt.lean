-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_tgt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:25:46.202167+00:00
-- url     : https://prove2.me/submissions/16de1dc6-d87e-40fc-8199-a352c134f74a

import Mathlib
import Theorems.hex_45.hex_3e.Thm_RecoveryStorage3SUM_QR_t0
import Theorems.hex_46.hex_75.Thm_RecoveryStorage3SUM_QR_t1a
import Theorems.hex_e4.hex_ec.Thm_RecoveryStorage3SUM_QR_t1b
import Theorems.hex_43.hex_f4.Thm_RecoveryStorage3SUM_QR_t2
import Theorems.hex_04.hex_d1.Thm_RecoveryStorage3SUM_QR_t3
import Theorems.hex_13.hex_17.Thm_RecoveryStorage3SUM_QR_t4

set_option autoImplicit false


namespace RS3_QTG_C

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

/-! ## Cells -/

theorem ub_pos (X : QCtx) : 0 < X.ub := by unfold QCtx.ub; omega

theorem cell_inj (X : QCtx) (k m m' : ℕ) (h : X.cell k m = X.cell k m') : m = m' := by
  unfold QCtx.cell at h
  exact Nat.eq_of_mul_eq_mul_left (ub_pos X) (by omega)

theorem cell_ne (X : QCtx) {k k' : ℕ} (m m' : ℕ) (hk : k < X.ub) (hk' : k' < X.ub) (h : k ≠ k') :
    X.cell k m ≠ X.cell k' m' := by
  unfold QCtx.cell; intro heq
  have h1 : k + X.ub * m = k' + X.ub * m' := by omega
  have h2 := congrArg (· % X.ub) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
  exact h h2

theorem cell_ge (X : QCtx) (k m : ℕ) : X.gb ≤ X.cell k m := by unfold QCtx.cell; omega

theorem cell_cast (X : QCtx) (k m : ℕ) :
    ((X.cell k m : ℕ) : ℤ) = (m : ℤ) * X.ub + (X.gb + k) := by
  unfold QCtx.cell; push_cast; ring

theorem gRun_lt (X : QCtx) {j : ℕ} (hj : j < X.JJ) : X.gRun j + 2 ≤ X.ub := by
  unfold QCtx.gRun QCtx.ub
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

/-- The marks region of every target is a valid region id. -/
theorem tg0_lt (X : QCtx) {j i : ℕ} (hj : j < X.JJ) (hi : i < X.cs.length) :
    tg0 X j i + X.KK * X.LL < X.ub := by
  unfold tg0 QCtx.gRun QCtx.ub
  have h1 : i * X.KK * X.LL + X.KK * X.LL ≤ X.cs.length * X.KK * X.LL := by
    have : (i + 1) * X.KK * X.LL ≤ X.cs.length * X.KK * X.LL :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
    rw [Nat.succ_mul, Nat.add_mul] at this; exact this
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem tg0_ge (X : QCtx) (j i : ℕ) : X.gRun j + 2 ≤ tg0 X j i := by unfold tg0; omega

theorem gRun_ge (X : QCtx) (j : ℕ) : 4 ≤ X.gRun j := by unfold QCtx.gRun; omega

/-! ## Linked lists -/

theorem llist_frame (e e' : ℕ → ℤ) (nx : ℕ → ℕ) : ∀ f h,
    (∀ u ∈ llist e nx h f, e' (nx u) = e (nx u)) → llist e' nx h f = llist e nx h f := by
  intro f
  induction f with
  | zero => intro h _; rfl
  | succ f ih =>
    intro h hf
    simp only [llist] at hf ⊢
    split_ifs with h0
    · rfl
    · rw [if_neg h0] at hf
      have h1 := hf _ List.mem_cons_self
      rw [h1, ih _ (fun u hu => hf u (List.mem_cons_of_mem _ hu))]

/-! ## Frames -/

section frames

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem varsOK_fr (g : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 14 → Z'.v y = Z.v y) (hg : Z'.v vGK = g) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨by rw [hv vN (by decide)]; exact h1, by rw [hv vW (by decide)]; exact h2,
    by rw [hv vQB (by decide)]; exact h3, by rw [hv vNA (by decide)]; exact h4,
    by rw [hv vNB (by decide)]; exact h5, by rw [hv vNC (by decide)]; exact h6,
    by rw [hv vJJ (by decide)]; exact h7, by rw [hv vKK (by decide)]; exact h8,
    by rw [hv vLL (by decide)]; exact h9, by rw [hv vTT (by decide)]; exact h10,
    by rw [hv vSS (by decide)]; exact h11, by rw [hv vMX (by decide)]; exact h12,
    by rw [hv vGB (by decide)]; exact h13, by rw [hv vUB (by decide)]; exact h14, hg⟩

/-- `MemOK` depends on the stored region, regions `0..2`, the regions `≥ g` and three arrays. -/
theorem memOK_fr (g : ℕ) {e e' : ℕ → ℤ} {a a' : Fin NA → ℕ → ℤ}
    (h : MemOK X Rl runs dr g e a)
    (hlo : ∀ q, q < X.gb → e' q = e q)
    (hreg : ∀ k m, (k < 3 ∨ g ≤ k) → e' (X.cell k m) = e (X.cell k m))
    (ha0 : a' aOFFP = a aOFFP) (ha1 : a' aOFFT = a aOFFT) (ha2 : a' aPR = a aPR) :
    MemOK X Rl runs dr g e' a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k hk hk' => (hlo k hk').trans (h1 k hk hk'), fun j => by rw [ha2]; exact h2 j,
    fun j k i => by rw [ha0, ha1]; exact h3 j k i, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun k hk hk' m => by rw [hreg k m (Or.inr hk)]; exact h7 k hk hk' m, h8⟩
  · rw [hreg 0 _ (Or.inl (by decide))]; exact h4 v hv
  · rw [hreg 1 _ (Or.inl (by decide))]; exact h5 v hv
  · rw [hreg 2 _ (Or.inl (by decide))]; exact h6 v hv

theorem memOK_mono {g g' : ℕ} {e : ℕ → ℤ} {a : Fin NA → ℕ → ℤ} (h : MemOK X Rl runs dr g e a)
    (hg : g ≤ g') (hg' : g' ≤ X.ub) : MemOK X Rl runs dr g' e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun k hk hk' m => h7 k (by omega) hk' m, hg'⟩

theorem bitOK_fr {e e' : ℕ → ℤ} (h : BitOK X Rl e)
    (hreg : ∀ k m, k < 3 → e' (X.cell k m) = e (X.cell k m)) : BitOK X Rl e' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun v hv => by rw [hreg 0 _ (by decide)]; exact h1 v hv,
    fun v hv => by rw [hreg 1 _ (by decide)]; exact h2 v hv,
    fun v hv => by rw [hreg 2 _ (by decide)]; exact h3 v hv⟩

theorem bk_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Bk X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j) m) = e (X.cell (X.gRun j) m)) : Bk X runs j e' := by
  intro hj ρ hρ
  obtain ⟨h1, h2⟩ := h hj ρ hρ
  refine ⟨?_, by rw [hreg]; exact h2⟩
  rw [hreg, llist_frame e e' _ _ _ (fun u _ => hreg _)]
  exact h1

theorem cg_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Cg X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j + 1) m) = e (X.cell (X.gRun j + 1) m)) : Cg X runs j e' :=
  fun hj r hr => by rw [hreg]; exact h hj r hr

theorem stampBd_fr (s : ℕ) {e e' : ℕ → ℤ} (h : StampBd X s e)
    (hreg : ∀ m, e' (X.cell 3 m) = e (X.cell 3 m)) : StampBd X s e' :=
  fun m => by rw [hreg]; exact h m

/-- The variables read by `TCom`. -/
def TV (y : Fin NV) : Prop :=
  (y : ℕ) = 17 ∨ (y : ℕ) = 19 ∨ (y : ℕ) = 20 ∨ (y : ℕ) = 22 ∨ (y : ℕ) = 23 ∨ (y : ℕ) = 24 ∨
    (y : ℕ) = 25 ∨ (y : ℕ) = 31 ∨ (y : ℕ) = 32 ∨ (y : ℕ) = 39

/-- `TCom` depends on the `TV` variables, `ANS`, and regions `0..3`, `gRun j`, `gRun j + 1`. -/
theorem tcom_fr (j : Fin X.JJ) (i : ℕ) {Z Z' : ZS} (h : TCom X Rl runs dr j i Z)
    (hv : ∀ y : Fin NV, TV y → Z'.v y = Z.v y)
    (hreg : ∀ k m, (k < 4 ∨ k = X.gRun j ∨ k = X.gRun j + 1) → Z'.e (X.cell k m) = Z.e (X.cell k m))
    (ha : Z'.a aANS = Z.a aANS) : TCom X Rl runs dr j i Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have v : ∀ y : Fin NV, TV y → Z'.v y = Z.v y := hv
  refine ⟨stampBd_fr X _ h1 (fun m => hreg 3 m (Or.inl (by decide))),
    fun i' hi' => by rw [ha]; exact h2 i' hi',
    by rw [v vJ (by unfold TV; decide)]; exact h3, by rw [v vONE (by unfold TV; decide)]; exact h4,
    bk_fr X runs j h5 (fun m => hreg _ m (Or.inr (Or.inl rfl))),
    cg_fr X runs j h6 (fun m => hreg _ m (Or.inr (Or.inr rfl))),
    by rw [v vI (by unfold TV; decide)]; exact h7, by rw [v vONE2 (by unfold TV; decide)]; exact h8,
    bitOK_fr X Rl h9 (fun k m hk => hreg k m (Or.inl (by omega))),
    by rw [v vC (by unfold TV; decide)]; exact h10, by rw [v vP (by unfold TV; decide)]; exact h11,
    by rw [v vR (by unfold TV; decide)]; exact h12, by rw [v vGW (by unfold TV; decide)]; exact h13,
    by rw [v vMW (by unfold TV; decide)]; exact h14, by rw [v vKL (by unfold TV; decide)]; exact h15⟩

theorem discList_fr (D : Finset ℤ) {Z Z' : ZS} (h : DiscList D Z) (hv : Z'.v vND = Z.v vND)
    (ha : ∀ t, Z'.a aDISC t = Z.a aDISC t) : DiscList D Z' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, by rw [hv]; exact h3, fun t ht => by rw [ha]; exact h4 t ht⟩

theorem marks_fr (g : ℕ) (D : Finset ℤ) {e e' : ℕ → ℤ} (h : Marks X g D e)
    (hreg : ∀ m, e' (X.cell g m) = e (X.cell g m)) : Marks X g D e' :=
  fun m => by rw [hreg]; exact h m

theorem freshTo_fr (g g₁ : ℕ) {e e' : ℕ → ℤ} (h : FreshTo X g g₁ e)
    (hreg : ∀ k m, g ≤ k → k < g₁ → e' (X.cell k m) = e (X.cell k m)) : FreshTo X g g₁ e' :=
  fun k hk hk' m => by rw [hreg k m hk hk']; exact h k hk hk' m

end frames

end RS3_QTG_C


namespace RS3_QTG

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR
open RecoveryStorage3SUM.Variant (lg iroot rootP)

theorem iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [zero_pow hv.ne'])

theorem rootP_le (n u v k : ℕ) (hv : 0 < v) (hu : u ≤ k * v) : rootP n u v ≤ (n + 1) ^ k := by
  have h1 := iroot_pow_le (n ^ u) v hv
  have h2 : n ^ u ≤ ((n + 1) ^ k) ^ v := by
    rw [← pow_mul]
    calc n ^ u ≤ (n + 1) ^ u := Nat.pow_le_pow_left (Nat.le_succ n) u
      _ ≤ (n + 1) ^ (k * v) := Nat.pow_le_pow_right (Nat.succ_pos n) hu
  exact (Nat.pow_le_pow_iff_left hv.ne').mp (h1.trans h2)

theorem len_sub (l l' : List ℤ) (hn : l.Nodup) (hs : ∀ a ∈ l, a ∈ l') : l.length ≤ l'.length := by
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card (fun a ha => by simp at ha ⊢; exact hs a ha)).trans
    (List.toFinset_card_le l')

theorem w_eq (X : QCtx) : X.w = X.S.b * (Nat.log 2 (X.n + 2) + 1) := rfl

theorem M_bounds (cJ cK q H : ℕ) :
    let M := (cJ + 1) * (cK + 1) * (q + 1) * (H + 1)
    1 ≤ M ∧ cJ ≤ M ∧ cK ≤ M ∧ q ≤ M ∧ H ≤ M ∧ cJ * cK ≤ M ∧ cJ * cK * q ≤ M := by
  intro M
  have key : ∀ x y : ℕ, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  have m3 : (cJ + 1) * (cK + 1) * (q + 1) ≤ M := key _ _ (by omega)
  have m2 : (cJ + 1) * (cK + 1) ≤ M := le_trans (key _ _ (by omega)) m3
  have m1 : cJ + 1 ≤ M := le_trans (key _ _ (by omega)) m2
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by have := Nat.le_mul_of_pos_left (cK + 1) (show 0 < cJ + 1 by omega); omega) m2
  · exact le_trans (by
      have := Nat.le_mul_of_pos_left (q + 1) (show 0 < (cJ + 1) * (cK + 1) by positivity)
      omega) m3
  · have := Nat.le_mul_of_pos_left (H + 1)
      (show 0 < (cJ + 1) * (cK + 1) * (q + 1) by positivity)
    show H ≤ (cJ + 1) * (cK + 1) * (q + 1) * (H + 1); omega
  · exact le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) m2
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Nat.le_succ _)) m3

theorem arithY (A M kp J K L T Rp cs as bs Mx n cJ cK q H : ℕ) (hA1 : 1 ≤ A) (hM1 : 1 ≤ M)
    (hcJ : cJ ≤ M) (hcK : cK ≤ M) (hq : q ≤ M) (hH : H ≤ M) (hcJK : cJ * cK ≤ M)
    (hcJKq : cJ * cK * q ≤ M) (hJ : J ≤ cJ * A) (hK : K ≤ cK * A) (hL : L ≤ 6 * A ^ 3)
    (hT : T ≤ A) (hRp : Rp ≤ A ^ 5) (hcs : cs ≤ q * A) (has : as ≤ A) (hbs : bs ≤ A)
    (hMx : Mx ≤ H * A ^ kp) (hn : n ≤ A) :
    4 + as + bs + cs + (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) + 32 * (J * K * L + cs + J) +
      J + K + L + T + 2 * Rp + n + K * L + 200 ≤ 1024 * (M ^ 2 * A ^ (kp + 6)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M ^ 2 * A ^ (kp + 6) := ⟨_, rfl⟩
  rw [← hY]
  have hAp : ∀ j, j ≤ kp + 6 → A ^ j ≤ A ^ (kp + 6) := fun j hj => Nat.pow_le_pow_right hA1 hj
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hMY : ∀ j, j ≤ kp + 6 → M * A ^ j ≤ Y := by
    intro j hj
    rw [hY]
    exact Nat.mul_le_mul hMM (hAp j hj)
  have hA6 : A ≤ A ^ 6 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 6 := Nat.pow_le_pow_right hA1 (by norm_num)
  have h6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have hMA6 : 1 ≤ M * A ^ 6 := Nat.mul_le_mul hM1 h6
  have hub : 5 + J * (2 + cs * K * L) ≤ 13 * (M * A ^ 6) := by
    have e1 : J * (2 + cs * K * L) ≤ (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) := by
      gcongr
    have e2 : (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) =
        2 * (cJ * A) + 6 * ((cJ * cK * q) * A ^ 6) := by ring
    have e3 : cJ * A ≤ M * A ^ 6 := Nat.mul_le_mul hcJ hA6
    have e4 : (cJ * cK * q) * A ^ 6 ≤ M * A ^ 6 := Nat.mul_le_mul_right _ hcJKq
    omega
  have hkp1 : 1 ≤ M * A ^ kp := Nat.mul_le_mul hM1 (Nat.one_le_pow _ _ hA1)
  have hmx : 4 * Mx + 1 ≤ 5 * (M * A ^ kp) := by
    have := Nat.mul_le_mul_right (A ^ kp) hH
    omega
  have hP1 : (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ 65 * Y := by
    calc (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ (13 * (M * A ^ 6)) * (5 * (M * A ^ kp)) :=
          Nat.mul_le_mul hub hmx
      _ = 65 * Y := by rw [hY]; ring
  have hJKL : J * K * L ≤ 6 * Y := by
    calc J * K * L ≤ (cJ * A) * (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * ((cJ * cK) * A ^ 5) := by ring
      _ ≤ 6 * (M * A ^ 5) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 5 (by omega)
  have hKL : K * L ≤ 6 * Y := by
    calc K * L ≤ (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * (cK * A ^ 4) := by ring
      _ ≤ 6 * (M * A ^ 4) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 4 (by omega)
  have hY1 : ∀ x, x ≤ M → x * A ≤ Y := fun x hx => by
    calc x * A ≤ M * A ^ 1 := by rw [pow_one]; gcongr
      _ ≤ Y := hMY 1 (by omega)
  have hA' : A ≤ Y := by have := hY1 1 hM1; omega
  have hcsY : cs ≤ Y := hcs.trans (hY1 q hq)
  have hJY : J ≤ Y := hJ.trans (hY1 cJ hcJ)
  have hKY : K ≤ Y := hK.trans (hY1 cK hcK)
  have hLY : L ≤ 6 * Y := hL.trans (by
    gcongr
    calc A ^ 3 ≤ M * A ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 3 (by omega))
  have hRpY : Rp ≤ Y := hRp.trans (by
    calc A ^ 5 ≤ M * A ^ 5 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 5 (by omega))
  have hY0 : 1 ≤ Y := le_trans hA1 hA'
  omega

theorem exp_bound (b l kp bQ bF lH lq cJ cK : ℕ) (hl : 1 ≤ l)
    (hb : 16 * (bQ + bF + kp + lH + lq + cJ + cK + 8) ≤ b) :
    10 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) + l * (kp + 6) + 4 ≤ b * l ∧ 16 ≤ b * l := by
  set β := bQ + bF + kp + lH + lq + cJ + cK + 8
  have h1 : kp + 6 ≤ β := by omega
  have h2 : 14 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) ≤ 15 * β := by omega
  have h3 : 16 * β * l ≤ b * l := Nat.mul_le_mul_right _ hb
  have h4 : l * (kp + 6) ≤ β * l := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
  have h5 : 15 * β ≤ 15 * β * l := Nat.le_mul_of_pos_right _ hl
  refine ⟨by nlinarith, by nlinarith⟩

/-- The poly part of all addresses and read values is `< 2^(w-3)`. -/
theorem poly_bound (X : QCtx) (hS : X.S.OK) :
    4 + X.as'.length + X.bs'.length + X.cs.length + X.ub * (4 * X.Mx + 1) +
      32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ + X.KK + X.LL + X.TT + 2 * X.Rp +
      X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 3) ∧ 16 ≤ X.w := by
  obtain ⟨hc0, hac0, -, -, -, -, -, -, hb⟩ := hS
  have hc : 0 < X.cfg.c := hc0
  have hac : 2 * X.cfg.a ≤ X.cfg.c := hac0
  have hn : X.as.length = X.n := X.hleg.as_length
  set l := Nat.log 2 (X.n + 2) + 1 with hl
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ l := ⟨_, rfl⟩
  have hnA : X.n + 2 ≤ A := hA ▸ (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hlA : l ≤ A := hA ▸ (Nat.lt_two_pow_self).le
  have hl1 : 1 ≤ l := by omega
  have hA1 : 1 ≤ A := by omega
  have hlg : lg X.as.length = l := by rw [hn]; rfl
  have hJ : X.JJ ≤ X.cfg.cJ * A := by
    show X.cfg.cJ * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hK : X.KK ≤ X.cfg.cK * A := by
    show X.cfg.cK * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hr1 : ∀ u v, 0 < v → u ≤ v → max 1 (rootP X.as.length u v) ≤ A := by
    intro u v hv huv
    have := rootP_le X.as.length u v 1 hv (by omega)
    have h' : (X.as.length + 1) ^ 1 ≤ A := by rw [pow_one, hn]; omega
    omega
  have hL : X.LL ≤ 6 * A ^ 3 := by
    show 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) *
      lg X.as.length ^ 2) ≤ _
    rw [hlg]
    have h1 := hr1 (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c) (by omega) (by omega)
    have h2 : l ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hlA 2
    calc 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) * l ^ 2)
        ≤ 6 * (A * A ^ 2) := by gcongr
      _ = 6 * A ^ 3 := by ring
  have hT : X.TT ≤ A := hr1 (2 * X.cfg.a) X.cfg.c hc hac
  have hRp : X.Rp ≤ A ^ 5 := by
    show rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * lg X.as.length ^ 3 ≤ _
    rw [hlg]
    have h1 := rootP_le X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) 2 (by omega)
      (by omega)
    have h1' : (X.as.length + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : l ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hlA 3
    calc rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * l ^ 3
        ≤ A ^ 2 * A ^ 3 := Nat.mul_le_mul (h1.trans h1') h2
      _ = A ^ 5 := by ring
  have hcs : X.cs.length ≤ X.S.q * A :=
    X.hq.cs_length.trans (Nat.mul_le_mul_left _ (by omega))
  have has : X.as'.length ≤ A := by
    have := len_sub X.as' X.as X.hq.as'_nodup X.hq.as'_subset; omega
  have hbs : X.bs'.length ≤ A := by
    have := len_sub X.bs' X.bs X.hq.bs'_nodup X.hq.bs'_subset
    have := X.hleg.bs_length; omega
  have hMx : X.Mx ≤ X.S.H * A ^ X.S.kp := by
    show X.S.H * (X.n + 2) ^ X.S.kp ≤ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnA _)
  obtain ⟨hM1, hcJ, hcK, hq, hH, hcJK, hcJKq⟩ := M_bounds X.cfg.cJ X.cfg.cK X.S.q X.S.H
  have hsum := arithY A _ X.S.kp X.JJ X.KK X.LL X.TT X.Rp X.cs.length X.as'.length
    X.bs'.length X.Mx X.n X.cfg.cJ X.cfg.cK X.S.q X.S.H hA1 hM1 hcJ hcK hq hH hcJK hcJKq hJ hK hL
    hT hRp hcs has hbs hMx (by omega)
  have hub : X.ub = 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) := rfl
  rw [← hub] at hsum
  set lq := Nat.log 2 (X.S.q + 1)
  set lH := Nat.log 2 X.S.H
  have hMp : (X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1) ≤
      2 ^ (X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)) := by
    rw [pow_add, pow_add, pow_add]
    have e1 : X.cfg.cJ + 1 ≤ 2 ^ X.cfg.cJ := Nat.lt_two_pow_self
    have e2 : X.cfg.cK + 1 ≤ 2 ^ X.cfg.cK := Nat.lt_two_pow_self
    have e3 : X.S.q + 1 ≤ 2 ^ (lq + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have e4 : X.S.H + 1 ≤ 2 ^ (lH + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    gcongr
  set γ := X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)
  have hYp : 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
      A ^ (X.S.kp + 6)) ≤ 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by
    have : ((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 ≤ (2 ^ γ) ^ 2 :=
      Nat.pow_le_pow_left hMp 2
    have e1 : A ^ (X.S.kp + 6) = 2 ^ (l * (X.S.kp + 6)) := by rw [hA, ← pow_mul]
    have e2 : (2 ^ γ) ^ 2 = 2 ^ (2 * γ) := by rw [← pow_mul, mul_comm]
    calc 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
          A ^ (X.S.kp + 6)) ≤ 1024 * ((2 ^ γ) ^ 2 * A ^ (X.S.kp + 6)) := by gcongr
      _ = 2 ^ 10 * 2 ^ (2 * γ) * 2 ^ (l * (X.S.kp + 6)) := by rw [e1, e2]; ring
      _ = 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by rw [← pow_add, ← pow_add]
  obtain ⟨hexp, hw16⟩ := exp_bound X.S.b l X.S.kp X.S.G.bQ X.S.G.bF lH lq X.cfg.cJ X.cfg.cK hl1 hb
  have hw : X.w = X.S.b * l := rfl
  refine ⟨lt_of_le_of_lt (hsum.trans hYp) ?_, by rw [hw]; exact hw16⟩
  exact Nat.pow_lt_pow_right (by norm_num) (by rw [hw]; omega)

/-- The stored words fit: `W < 2^(w-2)`. -/
theorem W_bound (X : QCtx) (hw : 4 ≤ X.w) : X.W < 2 ^ (X.w - 2) := by
  have h1 : X.W * X.w < 2 ^ X.w := by
    have := X.hsto.1
    have h2 := (X.mP 0).isLt
    unfold QCtx.W QCtx.ws; rw [← this]; exact h2
  have h3 : 2 ^ X.w = 2 ^ (X.w - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  by_contra h
  push Not at h
  have : 2 ^ (X.w - 2) * 4 ≤ X.W * X.w := Nat.mul_le_mul h hw
  omega

/-- Everything we address or read is `< 2^(w-1)`. -/
theorem big_bound (X : QCtx) (hS : X.S.OK) :
    X.gb + X.ub * (4 * X.Mx + 1) + 32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ +
      X.KK + X.LL + X.TT + 2 * X.Rp + X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 1) ∧ 16 ≤ X.w := by
  obtain ⟨h1, hw⟩ := poly_bound X hS
  have h2 := W_bound X (by omega)
  have e1 : 2 ^ (X.w - 2) = 2 ^ (X.w - 3) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have e2 : 2 ^ (X.w - 1) = 2 ^ (X.w - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨?_, hw⟩
  unfold QCtx.gb
  omega


theorem kl_bound (X : QCtx) (hS : X.S.OK) : ((X.KK * X.LL : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
  obtain ⟨h, -⟩ := big_bound X hS
  have : X.KK * X.LL < 2 ^ (X.w - 1) := by omega
  exact_mod_cast this

theorem lgn_le_LL (X : QCtx) : X.lgn ≤ X.LL := by
  have hn : X.as.length = X.n := X.hleg.as_length
  show X.lgn ≤ 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) *
    lg X.as.length ^ 2)
  have hlg : lg X.as.length = X.lgn := by rw [hn]; rfl
  rw [hlg]
  have h1 : 1 ≤ max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) := le_max_left _ _
  have h2 : X.lgn ≤ X.lgn ^ 2 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem cost_le (X : QCtx) (k0 k1a k1b k2 k3 k4 : ℕ) :
    k0 * (X.lgn + 1) + (X.KK * X.LL * (k1a * shCall X + k1b + 7) + 12 +
      (k2 * shTgt X + (k3 * shTgt X + k4))) ≤
      (k0 + k1a + k1b + k2 + k3 + k4 + 19) * shTgt X := by
  have hL := lgn_le_LL X
  set sh := shTgt X with hsh
  have h1 : X.lgn + 1 ≤ sh := by
    simp only [hsh, shTgt]; nlinarith [Nat.zero_le (X.KK * X.LL * (fnSteps X + X.lgn +
      X.kp * X.lgn + Nat.log 2 X.H + 4))]
  have h2 : X.KK * X.LL * shCall X ≤ sh := by
    have : fnSteps X + X.lgn + 1 ≤ fnSteps X + X.lgn + X.kp * X.lgn + Nat.log 2 X.H + 4 := by omega
    have h' := Nat.mul_le_mul_left (X.KK * X.LL) this
    simp only [hsh, shTgt, shCall]
    omega
  have h3 : X.KK * X.LL ≤ sh := by
    have : 1 ≤ shCall X := by simp only [shCall]; omega
    nlinarith
  have h4 : 1 ≤ sh := by omega
  have e1 : X.KK * X.LL * (k1a * shCall X + k1b + 7) = k1a * (X.KK * X.LL * shCall X) + (k1b + 7) * (X.KK * X.LL) := by ring
  rw [e1]
  have := Nat.mul_le_mul_left k0 h1
  have := Nat.mul_le_mul_left k1a h2
  have := Nat.mul_le_mul_left (k1b + 7) h3
  have := Nat.mul_le_mul_left (k4 + 12) h4
  nlinarith

def tgtCode (c0 c1a c1b c2 c3 c4 : HS) : HS :=
  .seq c0 (.seq (forLoop vU vKL vUcv vONE3 (.seq c1a c1b)) (.seq c2 (.seq c3 c4)))

theorem dinv_fr (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (i u : ℕ) (Z : ZS)
    (x : Fin NV) (v : ℤ) (hx : x = vU ∨ x = vUcv ∨ x = vONE3) (h : DInv X Rl runs dr j i u Z) :
    DInv X Rl runs dr j i u (Z.setv x v) := by
  have hv : ∀ y : Fin NV, ((y : ℕ) < 28 ∨ 31 ≤ (y : ℕ)) → (Z.setv x v).v y = Z.v y := by
    intro y hy
    simp only [ZS.setv_v]
    rw [if_neg]
    rintro rfl
    rcases hx with rfl | rfl | rfl <;> exact absurd hy (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨RS3_QTG_C.varsOK_fr X Rl _ h1 (fun y hy => hv y (by omega)) ((hv vGK (by decide)).trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
    h2, h3, h4, RS3_QTG_C.discList_fr _ h5 (hv vND (by decide)) (fun _ => rfl),
    RS3_QTG_C.tcom_fr X Rl runs dr j i h6 (fun y hy => hv y (by unfold RS3_QTG_C.TV at hy; omega))
      (fun _ _ _ => rfl) rfl⟩

end RS3_QTG

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RS3_QTG in
/-- `ph_tgt` under the two interface amendments (exact bitmaps, `|Qfn| ≤ bQ`). -/
theorem ph_tgt_core (S : QSt) (hS : S.OK) (hQL : S.G.Qfn.length ≤ S.G.bQ) :
    ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ)
      (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ i < X.cs.length, ∀ Z : ZS, TInv X Rl runs dr j i Z → BitOK X Rl Z.e →
        Z.v vI = i → Z.v vONE2 = 1 → Z.v vNC = X.cs.length →
        ZRuns E X.w ph Z (k₀ * shTgt X) (fun Z' => (TInv X Rl runs dr j (i + 1) Z' ∧
          BitOK X Rl Z'.e) ∧ Z'.v vI = Z.v vI ∧ Z'.v vNC = Z.v vNC ∧ Z'.v vONE2 = Z.v vONE2) := by
  obtain ⟨c0, f0, g0, k0, h0⟩ := t0 S hS
  obtain ⟨c1a, f1a, g1a, k1a, h1a⟩ := t1a S hS hQL
  obtain ⟨c1b, f1b, g1b, k1b, h1b⟩ := t1b S hS
  obtain ⟨c2, f2, g2, k2, h2⟩ := t2 S hS
  obtain ⟨c3, f3, g3, k3, h3⟩ := t3 S hS
  obtain ⟨c4, f4, g4, k4, h4⟩ := t4 S hS
  refine ⟨tgtCode c0 c1a c1b c2 c3 c4, ?_, ?_, k0 + k1a + k1b + k2 + k3 + k4 + 19, ?_⟩
  · simp [tgtCode, forLoop, HS.CoinFree, f0, f1a, f1b, f2, f3, f4]
  · simp [tgtCode, forLoop, HS.EvalFree, g0, g1a, g1b, g2, g3, g4]
  intro X hXS E Rl runs dr hst j hj i hi Z hT hB hI hO hNC
  set jF : Fin X.JJ := ⟨j, hj⟩ with hjF
  have hX : X.S.OK := hXS ▸ hS
  refine ZRuns.mono (k := k0 * (X.lgn + 1) + (X.KK * X.LL * (k1a * shCall X + k1b + 7) + 12 +
      (k2 * shTgt X + (k3 * shTgt X + k4)))) ?_ (cost_le X k0 k1a k1b k2 k3 k4) (fun Z' h => h)
  refine ZRuns.seq (h0 X hXS E Rl runs dr hst jF i hi Z hT hB hI hO) (fun Z1 hZ1 => ?_)
  have hKL1 : Z1.v vKL = ((X.KK * X.LL : ℕ) : ℤ) := by
    rw [hZ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; push_cast; rfl
  refine ZRuns.seq (zfor vU vKL vUcv vONE3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq c1a c1b) (X.KK * X.LL) (k1a * shCall X + k1b)
    (kl_bound X hX) (fun u Z => DInv X Rl runs dr jF i u Z)
    (fun u Z x v hx h => dinv_fr X Rl runs dr jF i u Z x v hx h) ?_ Z1 hZ1 hKL1) (fun Z2 hZ2 => ?_)
  · intro u hu Z hD hU hO3 hK
    refine ZRuns.seq (h1a X hXS E Rl runs dr hst jF i hi u hu Z hD hU hO3) (fun Z' hC => ?_)
    refine (h1b X hXS E Rl runs dr hst jF i hi u hu Z' hC).mono le_rfl ?_
    rintro Z'' ⟨hD', hU', hO'⟩
    refine ⟨hD', by rw [hU', hU], ?_, by rw [hO', hO3]⟩
    rw [hK, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; push_cast; rfl
  refine ZRuns.seq (h2 X hXS E Rl runs dr hst jF i hi Z2 hZ2.1) (fun Z3 hZ3 => ?_)
  refine ZRuns.seq (h3 X hXS E Rl runs dr hst jF i hi Z3 hZ3) (fun Z4 hZ4 => ?_)
  refine (h4 X hXS E Rl runs dr hst jF i hi Z4 hZ4).mono le_rfl ?_
  rintro Z' ⟨hT', hB', hI', hNC', hO'⟩
  exact ⟨⟨hT', hB'⟩, by rw [hI', hI], by rw [hNC', hNC], by rw [hO', hO]⟩

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ i < X.cs.length, ∀ Z : ZS, TInv X Rl runs dr j i Z → Z.v vI = i →
        Z.v vONE2 = 1 → Z.v vNC = X.cs.length →
        ZRuns E X.w ph Z (k₀ * shTgt X) (fun Z' => TInv X Rl runs dr j (i + 1) Z' ∧
          Z'.v vI = Z.v vI ∧ Z'.v vNC = Z.v vNC ∧ Z'.v vONE2 = Z.v vONE2) := by
  obtain ⟨ph, hc, he, k₀, h⟩ := ph_tgt_core S hS hS.2.2.2.2.2.2.1
  refine ⟨ph, hc, he, k₀, fun X hXS E Rl runs dr hst j hj i hi Z hT hI hO hNC => ?_⟩
  have hB : BitOK X Rl Z.e := ⟨hT.2.1.2.2.2.1, hT.2.1.2.2.2.2.1, hT.2.1.2.2.2.2.2.1⟩
  refine (h X hXS E Rl runs dr hst j hj i hi Z hT hB hI hO hNC).mono le_rfl ?_
  rintro Z' ⟨⟨hT', -⟩, h1, h2, h3⟩
  exact ⟨hT', h1, h2, h3⟩
