-- Prove2me | solution 1 for NMAffExt.LBP.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:09:14.814068+00:00
-- url     : https://prove2.me/submissions/f36c4596-56c8-4141-a947-bb017e57e41f

import Mathlib
import Definitions.hex_70.hex_90.Def_QuadExt_Main_Sources
import Definitions.hex_90.hex_ef.Def_NMAffExt_LBP_Basic
import Definitions.hex_50.hex_ae.Def_NMAffExt_LBP_NonMalleable

open Matrix

namespace NMAffExt.LBP.LA3

lemma zmod2_all : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := zmod2_all z

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_cases z with rfl | rfl
  · simp
  · exact zmod2_one_add_one

lemma v_add_self {σ : Type*} (v : σ → ZMod 2) : v + v = 0 := by
  funext i; simp [zmod2_add_self]

lemma sgn_add_one (z : ZMod 2) : sgn (z + 1) = - sgn z := by
  rcases zmod2_cases z with rfl | rfl
  · simp [sgn]
  · simp [sgn, zmod2_one_add_one]

lemma sgn_mul_self (z : ZMod 2) : sgn z * sgn z = 1 := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn]

lemma abs_sgn_le (z : ZMod 2) : |sgn z| ≤ 1 := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn]

lemma ip_add_right {m : ℕ} (u x y : Fin m → ZMod 2) : ip u (x + y) = ip u x + ip u y := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_add_left {m : ℕ} (u v y : Fin m → ZMod 2) : ip (u + v) y = ip u y + ip v y := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_single_left {m : ℕ} (i : Fin m) (y : Fin m → ZMod 2) : ip (Pi.single i 1) y = y i := by
  simp [ip, Pi.single_apply]

lemma ip_single_right {m : ℕ} (i : Fin m) (u : Fin m → ZMod 2) : ip u (Pi.single i 1) = u i := by
  simp [ip, Pi.single_apply]

lemma ip_zero_right {m : ℕ} (u : Fin m → ZMod 2) : ip u 0 = 0 := by simp [ip]

lemma sum_sgn_ip {m : ℕ} (u : Fin m → ZMod 2) (hu : u ≠ 0) :
    ∑ y : Fin m → ZMod 2, sgn (ip u y) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have hi1 : u i = 1 := by
    rcases zmod2_cases (u i) with h | h
    · exact absurd h hi
    · exact h
  have h : ∑ y : Fin m → ZMod 2, sgn (ip u (y + Pi.single i 1)) =
      ∑ y : Fin m → ZMod 2, sgn (ip u y) :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2))) _ _
      (fun y => by rw [Equiv.coe_addRight])
  have h2 : ∀ y : Fin m → ZMod 2, sgn (ip u (y + Pi.single i 1)) = - sgn (ip u y) := by
    intro y
    rw [ip_add_right, ip_single_right, hi1, sgn_add_one]
  rw [Finset.sum_congr rfl (fun y _ => h2 y), Finset.sum_neg_distrib] at h
  linarith

lemma map_toReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : PMF α) (f : α → β)
    (b : β) : (p.map f b).toReal = ∑ a, if f a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top p a
    · simp

lemma exp_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : PMF α) (f : α → β)
    (w : β → ℝ) : ∑ b, (p.map f b).toReal * w b = ∑ a, (p a).toReal * w (f a) := by
  simp_rw [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

lemma unif_toReal (s : ℕ) (c : Fin s → ZMod 2) :
    (QuadExt.Main.unif (Fin s) c).toReal = 1 / 2 ^ s := by
  simp [QuadExt.Main.unif, PMF.uniformOfFintype_apply, ZMod.card]

lemma prodLaw_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : PMF α) (ν : PMF β) (a : α) (b : β) : prodLaw μ ν (a, b) = μ a * ν b := by
  simp only [prodLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  · intro a' _ ha'; simp [Ne.symm ha']
  · simp


lemma nm_corr {n m k : ℕ} {ε : ℝ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : IsNMAffExtInv k ε F) {u : Fin m → ZMod 2} (hu : u ≠ 0) {s : ℕ}
    (G : (Fin s → ZMod 2) → (Fin n → ZMod 2)) (hG : QuadExt.Main.IsAffineMap G)
    (hent : (k : ℝ) ≤ SSNonExt.minEntropy (QuadExt.Main.source G))
    (T : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hT : QuadExt.Main.IsAffineMap T)
    (hfp : ∀ x, T x ≠ x) (hinv : ∀ x, T (T x) = x) :
    |∑ c, sgn (ip u (F (G c))) * sgn (ip u (F (T (G c))))| ≤ 2 * ε * 2 ^ s := by
  have h := hF _ ⟨s, G, hG, rfl⟩ hent T hT hfp hinv
  unfold nmError SSNonExt.TV IsingLTL.BeliefProp.tvDist at h
  set μ := (QuadExt.Main.source G).map (fun x => (F x, F (T x))) with hμ
  set ν := prodLaw (QuadExt.Main.unif (Fin m)) ((QuadExt.Main.source G).map fun x => F (T x))
    with hν
  let w : (Fin m → ZMod 2) × (Fin m → ZMod 2) → ℝ := fun p => sgn (ip u p.1) * sgn (ip u p.2)
  have hμw : ∑ p, (μ p).toReal * w p =
      (1 / 2 ^ s) * ∑ c, sgn (ip u (F (G c))) * sgn (ip u (F (T (G c)))) := by
    rw [hμ, QuadExt.Main.source, PMF.map_comp, exp_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [unif_toReal]; rfl
  have hνw : ∑ p, (ν p).toReal * w p = 0 := by
    rw [Fintype.sum_prod_type]
    have : ∀ y y', (ν (y, y')).toReal * w (y, y') =
        sgn (ip u y) * ((1 / 2 ^ m) * ((((QuadExt.Main.source G).map fun x => F (T x)) y').toReal
          * sgn (ip u y'))) := by
      intro y y'
      rw [hν, prodLaw_apply, ENNReal.toReal_mul, unif_toReal]
      simp only [w]; ring
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_sgn_ip u hu, zero_mul]
  have hdiff : |∑ p, (μ p).toReal * w p - ∑ p, (ν p).toReal * w p| ≤
      ∑ p, |(μ p).toReal - (ν p).toReal| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← sub_mul, abs_mul]
    have : |w p| ≤ 1 := by
      simp only [w, abs_mul]
      exact mul_le_one₀ (abs_sgn_le _) (abs_nonneg _) (abs_sgn_le _)
    exact mul_le_of_le_one_right (abs_nonneg _) this
  rw [hμw, hνw, sub_zero, abs_mul] at hdiff
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  rw [abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ s)] at hdiff
  have := hdiff.trans (by linarith : ∑ p, |(μ p).toReal - (ν p).toReal| ≤ 2 * ε)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2] at this
  linarith

lemma minEnt_ge {n k s : ℕ} (G : (Fin s → ZMod 2) → (Fin n → ZMod 2))
    (hfib : ∀ x, (Finset.univ.filter (fun c => G c = x)).card ≤ 2) (hs : k + 1 ≤ s) :
    (k : ℝ) ≤ SSNonExt.minEntropy (QuadExt.Main.source G) := by
  unfold SSNonExt.minEntropy
  have hval : ∀ x, ((QuadExt.Main.source G) x).toReal =
      ((Finset.univ.filter (fun c => G c = x)).card : ℝ) / 2 ^ s := by
    intro x
    rw [QuadExt.Main.source, map_toReal]
    simp_rw [unif_toReal]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  set M := Finset.univ.sup' Finset.univ_nonempty fun x => ((QuadExt.Main.source G) x).toReal
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have hM : M ≤ (2 : ℝ) ^ ((1 : ℝ) - s) := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    rw [hval, Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfib x) h2.le
  have hMpos : 0 < M := by
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (G 0)))
    rw [hval]
    apply div_pos _ h2
    exact_mod_cast Finset.card_pos.2 ⟨0, by simp⟩
  have := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hMpos hM
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hk : (k : ℝ) + 1 ≤ s := by exact_mod_cast hs
  linarith


/-! ### Affine maps via the three-point identity (characteristic two) -/

def Aff3 {α β : Type*} [Add α] [Add β] (g : α → β) : Prop :=
  ∀ x y z, g (x + y + z) = g x + g y + g z

lemma aff3_of_isAffine {σ τ : Type} (g : (σ → ZMod 2) → (τ → ZMod 2))
    (h : QuadExt.Main.IsAffineMap g) : Aff3 g := by
  obtain ⟨ℓ, c, hg⟩ := h
  intro x y z
  simp only [hg, map_add]
  rw [show ℓ x + c + (ℓ y + c) + (ℓ z + c) = ℓ x + ℓ y + ℓ z + c + (c + c) by abel,
    v_add_self, add_zero]

lemma isAffine_of_aff3 {σ τ : Type} (g : (σ → ZMod 2) → (τ → ZMod 2)) (h : Aff3 g) :
    QuadExt.Main.IsAffineMap g := by
  have hadd : ∀ x y, g (x + y) + g 0 = (g x + g 0) + (g y + g 0) := by
    intro x y
    have := h x y 0
    rw [add_zero] at this
    rw [this]; abel
  refine ⟨(AddMonoidHom.mk' (fun x => g x + g 0) hadd).toZModLinearMap 2, g 0, fun x => ?_⟩
  simp only [AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.mk'_apply]
  rw [add_assoc, v_add_self, add_zero]

lemma aff3_comp {α β γ : Type*} [Add α] [Add β] [Add γ] {g : β → γ} {f : α → β}
    (hg : Aff3 g) (hf : Aff3 f) : Aff3 (fun x => g (f x)) := by
  intro x y z; simp only [hf x y z]; exact hg _ _ _

lemma aff3_linear {a b : ℕ} (L : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2)) :
    Aff3 (fun x => L x) := by
  intro x y z; simp [map_add]

lemma aff3_mulVec {a b : ℕ} (M : Matrix (Fin b) (Fin a) (ZMod 2)) :
    Aff3 (fun x : Fin a → ZMod 2 => M *ᵥ x) := by
  intro x y z; simp [mulVec_add]

lemma aff3_id {α : Type*} [Add α] : Aff3 (fun x : α => x) := fun _ _ _ => rfl

lemma aff3_add {α β : Type*} [Add α] [AddCommGroup β] {f g : α → β} (hf : Aff3 f) (hg : Aff3 g) :
    Aff3 (fun x => f x + g x) := by
  intro x y z; beta_reduce; rw [hf, hg]; abel

lemma aff3_const {α β : Type*} [Add α] [AddCommGroup β] (v : β) (hv : v + v = 0) :
    Aff3 (fun _ : α => v) := by
  intro x y z; beta_reduce; rw [add_assoc, hv, add_zero]

lemma aff3_sub {α β : Type*} [Add α] [AddCommGroup β] {f g : α → β} (hf : Aff3 f) (hg : Aff3 g) :
    Aff3 (fun x => f x - g x) := by
  intro x y z; beta_reduce; rw [hf, hg]; abel

lemma aff3_ip {α : Type*} [Add α] {n : ℕ} (φ : Fin n → ZMod 2) {f : α → (Fin n → ZMod 2)}
    (hf : Aff3 f) : Aff3 (fun x => ip φ (f x)) := by
  intro x y z; beta_reduce; rw [hf, ip_add_right, ip_add_right]

lemma aff3_smul {α : Type*} [Add α] {q : ℕ} {ψ : α → ZMod 2} (hψ : Aff3 ψ) (e : Fin q → ZMod 2) :
    Aff3 (fun x => ψ x • e) := by
  intro x y z; beta_reduce; rw [hψ, add_smul, add_smul]

/-! ### Counting identities -/

lemma count_phi {n : ℕ} (z : Fin n → ZMod 2) (x : ℝ) :
    ∑ φ : Fin n → ZMod 2, (if ip φ z = 1 then x else 0) = if z = 0 then 0 else 2 ^ (n - 1) * x := by
  by_cases hz : z = 0
  · simp [hz, ip_zero_right]
  · rw [if_neg hz]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    have hi1 : z i = 1 := by
      rcases zmod2_cases (z i) with h | h
      · exact absurd h hi
      · exact h
    have hsh : ∑ φ : Fin n → ZMod 2, (if ip (φ + Pi.single i 1) z = 1 then x else 0) =
        ∑ φ : Fin n → ZMod 2, (if ip φ z = 1 then x else 0) :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2))) _ _
        (fun y => by rw [Equiv.coe_addRight])
    have h1 : ∀ φ : Fin n → ZMod 2, (if ip (φ + Pi.single i 1) z = 1 then x else 0) =
        x - (if ip φ z = 1 then x else 0) := by
      intro φ
      rw [ip_add_left, ip_single_left, hi1]
      rcases zmod2_cases (ip φ z) with h | h
      · simp [h]
      · simp [h, zmod2_one_add_one]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul] at hsh
    have hn : n = (n - 1) + 1 := by have := i.2; omega
    have : ((2 ^ n : ℕ) : ℝ) = 2 * 2 ^ (n - 1) := by
      rw [hn]; push_cast; rw [pow_succ]; ring
    rw [this] at hsh
    linarith

lemma total {n d q : ℕ} (Δ : (Fin d → ZMod 2) → (Fin n → ZMod 2))
    (E : (Fin q → ZMod 2) → (Fin d → ZMod 2)) (h : (Fin d → ZMod 2) → ℝ) :
    ∑ a0 : Fin d → ZMod 2, ∑ φ : Fin n → ZMod 2, ∑ c : Fin q → ZMod 2,
      (if ip φ (Δ (a0 + E c)) = 1 then h (a0 + E c) else 0) =
    2 ^ q * ∑ a, (if Δ a = 0 then 0 else 2 ^ (n - 1) * h a) := by
  calc _ = ∑ a0 : Fin d → ZMod 2, ∑ c : Fin q → ZMod 2, ∑ φ : Fin n → ZMod 2,
      (if ip φ (Δ (a0 + E c)) = 1 then h (a0 + E c) else 0) := by
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ c : Fin q → ZMod 2, ∑ a0 : Fin d → ZMod 2, ∑ φ : Fin n → ZMod 2,
      (if ip φ (Δ (a0 + E c)) = 1 then h (a0 + E c) else 0) := Finset.sum_comm
    _ = ∑ c : Fin q → ZMod 2, ∑ a : Fin d → ZMod 2, ∑ φ : Fin n → ZMod 2,
      (if ip φ (Δ a) = 1 then h a else 0) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact Fintype.sum_equiv (Equiv.addRight (E c)) _ _ (fun y => by rw [Equiv.coe_addRight])
    _ = _ := by
        simp_rw [count_phi]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring


/-! ### One piece -/

lemma core {n m k d q r : ℕ} {ε : ℝ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : IsNMAffExtInv k ε F) {u : Fin m → ZMod 2} (hu : u ≠ 0)
    (B B' : (Fin d → ZMod 2) → (Fin n → ZMod 2)) (hB : Aff3 B) (hB' : Aff3 B')
    (Q₀ : Matrix (Fin r) (Fin n) (ZMod 2)) (J : Matrix (Fin r) (Fin d) (ZMod 2))
    (hQB : ∀ a, Q₀ *ᵥ B a = J *ᵥ a) (hQB' : ∀ a, Q₀ *ᵥ B' a = J *ᵥ a) (hq : k + 1 ≤ q)
    (E : (Fin q → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
    (R : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2)) (hR : ∀ c, R (J *ᵥ E c) = c)
    (a0 : Fin d → ZMod 2) (φ : Fin n → ZMod 2) (π : (Fin q → ZMod 2) → (Fin q → ZMod 2))
    (hπ : Aff3 π)
    (hπ1 : ∀ c, ip φ (B' (a0 + E (π c)) - B (a0 + E (π c))) = 1)
    (hππ : ∀ c, π (π c) = π c) (e : Fin q → ZMod 2)
    (hfib : ∀ c c', π c = π c' → c' = c ∨ c' = c + e) :
    |∑ c, sgn (ip u (F (B (a0 + E (π c))))) * sgn (ip u (F (B' (a0 + E (π c)))))| ≤
      2 * ε * 2 ^ q := by
  let Δ : (Fin d → ZMod 2) → (Fin n → ZMod 2) := fun a => B' a - B a
  let G : (Fin q → ZMod 2) → (Fin d → ZMod 2) := fun c => a0 + E (π c)
  let ψ' : (Fin n → ZMod 2) → (Fin d → ZMod 2) := fun x => a0 + E (π (R (Q₀ *ᵥ x - J *ᵥ a0)))
  let T : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => x + Δ (ψ' x)
  have hQΔ : ∀ a, Q₀ *ᵥ Δ a = 0 := by
    intro a; simp only [Δ, mulVec_sub, hQB, hQB', sub_self]
  have hψ'B : ∀ c, ψ' (B (G c)) = G c := by
    intro c; simp only [ψ', G]
    rw [hQB, mulVec_add, add_sub_cancel_left, hR, hππ]
  have hψ'T : ∀ x, ψ' (T x) = ψ' x := by
    intro x; simp only [T, ψ']; rw [mulVec_add, hQΔ, add_zero]
  have hTB : ∀ c, T (B (G c)) = B' (G c) := by
    intro c; simp only [T]; rw [hψ'B]; simp [Δ]
  have hfp : ∀ x, T x ≠ x := by
    intro x hx
    have h0 : Δ (ψ' x) = 0 := by simpa [T] using hx
    have := hπ1 (R (Q₀ *ᵥ x - J *ᵥ a0))
    change ip φ (Δ (ψ' x)) = 1 at this
    rw [h0, ip_zero_right] at this
    exact zero_ne_one this
  have hinv : ∀ x, T (T x) = x := by
    intro x
    change T x + Δ (ψ' (T x)) = x
    rw [hψ'T]; simp only [T]; rw [add_assoc, v_add_self, add_zero]
  have hΔa : Aff3 Δ := aff3_sub hB' hB
  have hψ'a : Aff3 ψ' := by
    have h1 : Aff3 (fun x : Fin n → ZMod 2 => Q₀ *ᵥ x - J *ᵥ a0) :=
      aff3_sub (aff3_mulVec Q₀) (aff3_const _ (v_add_self _))
    have h2 := aff3_comp (aff3_linear R) h1
    have h3 := aff3_comp hπ h2
    have h4 := aff3_comp (aff3_linear E) h3
    exact aff3_add (aff3_const a0 (v_add_self _)) h4
  have hTa : QuadExt.Main.IsAffineMap T :=
    isAffine_of_aff3 T (aff3_add aff3_id (aff3_comp hΔa hψ'a))
  have hGa : Aff3 G := aff3_add (aff3_const a0 (v_add_self _)) (aff3_comp (aff3_linear E) hπ)
  have hBGa : QuadExt.Main.IsAffineMap (fun c => B (G c)) :=
    isAffine_of_aff3 _ (aff3_comp hB hGa)
  have hinj : ∀ c c', B (G c) = B (G c') → π c = π c' := by
    intro c c' h
    have h1 : J *ᵥ G c = J *ᵥ G c' := by rw [← hQB, ← hQB, h]
    simp only [G, mulVec_add] at h1
    have h2 := congrArg R (add_left_cancel h1)
    rwa [hR, hR] at h2
  have hfib2 : ∀ x, (Finset.univ.filter (fun c => B (G c) = x)).card ≤ 2 := by
    intro x
    by_cases hne : (Finset.univ.filter (fun c => B (G c) = x)).Nonempty
    · obtain ⟨c0, hc0⟩ := hne
      have hsub : Finset.univ.filter (fun c => B (G c) = x) ⊆ {c0, c0 + e} := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc0
        have := hfib c0 c (hinj c0 c (hc0.trans hc.symm))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact this
      refine (Finset.card_le_card hsub).trans ?_
      exact (Finset.card_insert_le _ _).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hent := minEnt_ge (fun c => B (G c)) hfib2 hq
  have := nm_corr hF hu (fun c => B (G c)) hBGa hent T hTa hfp hinv
  simp only [hTB] at this
  exact this


lemma fiber_sum {q : ℕ} (ψ : (Fin q → ZMod 2) → ZMod 2) (e : Fin q → ZMod 2)
    (hshift : ∀ c, ψ (c + e) = ψ c + 1) (π : (Fin q → ZMod 2) → (Fin q → ZMod 2))
    (hπval : ∀ c, π c = if ψ c = 1 then c else c + e) (h : (Fin q → ZMod 2) → ℝ) :
    ∑ c, h (π c) = 2 * ∑ c, (if ψ c = 1 then h c else 0) := by
  have e1 : ∀ c, h (π c) = (if ψ c = 1 then h c else 0) + (if ψ c = 1 then 0 else h (c + e)) := by
    intro c; rw [hπval]; split_ifs <;> simp
  have e2 : ∑ c, (if ψ c = 1 then (0 : ℝ) else h (c + e)) =
      ∑ c, (if ψ (c + e) = 1 then (0 : ℝ) else h (c + e + e)) :=
    (Fintype.sum_equiv (Equiv.addRight e) _ _ (fun y => by rw [Equiv.coe_addRight])).symm
  have e3 : ∀ c, (if ψ (c + e) = 1 then (0 : ℝ) else h (c + e + e)) =
      (if ψ c = 1 then h c else 0) := by
    intro c
    rw [hshift, add_assoc, v_add_self, add_zero]
    rcases zmod2_cases (ψ c) with h0 | h0
    · simp [h0]
    · simp [h0, zmod2_one_add_one]
  simp_rw [e1, Finset.sum_add_distrib]
  rw [e2]; simp_rw [e3]; ring

lemma piece {n m k d q r : ℕ} {ε : ℝ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : IsNMAffExtInv k ε F) {u : Fin m → ZMod 2} (hu : u ≠ 0)
    (B B' : (Fin d → ZMod 2) → (Fin n → ZMod 2)) (hB : Aff3 B) (hB' : Aff3 B')
    (Q₀ : Matrix (Fin r) (Fin n) (ZMod 2)) (J : Matrix (Fin r) (Fin d) (ZMod 2))
    (hQB : ∀ a, Q₀ *ᵥ B a = J *ᵥ a) (hQB' : ∀ a, Q₀ *ᵥ B' a = J *ᵥ a) (hq : k + 1 ≤ q)
    (E : (Fin q → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
    (R : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2)) (hR : ∀ c, R (J *ᵥ E c) = c)
    (a0 : Fin d → ZMod 2) (φ : Fin n → ZMod 2) :
    |∑ c, (if ip φ (B' (a0 + E c) - B (a0 + E c)) = 1 then
        sgn (ip u (F (B (a0 + E c)))) * sgn (ip u (F (B' (a0 + E c)))) else 0)| ≤
      2 * ε * ∑ c, (if ip φ (B' (a0 + E c) - B (a0 + E c)) = 1 then (1 : ℝ) else 0) := by
  set ψ : (Fin q → ZMod 2) → ZMod 2 := fun c => ip φ (B' (a0 + E c) - B (a0 + E c)) with hψdef
  set g : (Fin q → ZMod 2) → ℝ :=
    fun c => sgn (ip u (F (B (a0 + E c)))) * sgn (ip u (F (B' (a0 + E c)))) with hgdef
  have hψ : Aff3 ψ := aff3_ip φ (aff3_sub (aff3_comp hB' (aff3_add (aff3_const a0 (v_add_self _))
    (aff3_linear E))) (aff3_comp hB (aff3_add (aff3_const a0 (v_add_self _)) (aff3_linear E))))
  change |∑ c, (if ψ c = 1 then g c else 0)| ≤ 2 * ε * ∑ c, (if ψ c = 1 then (1 : ℝ) else 0)
  have hcard : (∑ _c : Fin q → ZMod 2, (1 : ℝ)) = 2 ^ q := by
    simp [Finset.card_univ, ZMod.card]
  by_cases hconst : ∀ c, ψ c = ψ 0
  · rcases zmod2_cases (ψ 0) with h0 | h1
    · have : ∀ c, ψ c ≠ 1 := by intro c; rw [hconst c, h0]; decide
      simp [this]
    · have : ∀ c, ψ c = 1 := by intro c; rw [hconst c, h1]
      simp only [this, if_true]
      rw [hcard]
      exact core hF hu B B' hB hB' Q₀ J hQB hQB' hq E R hR a0 φ (fun c => c) aff3_id
        (fun c => this c) (fun c => rfl) 0 (fun c c' h => Or.inl h.symm)
  · push Not at hconst
    obtain ⟨e, he⟩ := hconst
    have hshift : ∀ c, ψ (c + e) = ψ c + 1 := by
      intro c
      have := hψ c e 0
      rw [add_zero] at this
      rw [this, add_assoc]
      congr 1
      rcases zmod2_cases (ψ e) with h1 | h1 <;> rcases zmod2_cases (ψ 0) with h2 | h2 <;>
        rw [h1, h2] at he ⊢ <;> first | exact absurd rfl he | decide
    let π : (Fin q → ZMod 2) → (Fin q → ZMod 2) := fun c => c + ψ c • e + e
    have hπval : ∀ c, π c = if ψ c = 1 then c else c + e := by
      intro c
      simp only [π]
      rcases zmod2_cases (ψ c) with h0 | h0
      · simp [h0]
      · simp [h0, add_assoc, v_add_self]
    have hπ1 : ∀ c, ψ (π c) = 1 := by
      intro c; rw [hπval]
      rcases zmod2_cases (ψ c) with h0 | h0
      · simp [h0, hshift]
      · simp [h0]
    have hππ : ∀ c, π (π c) = π c := by
      intro c; rw [hπval (π c), if_pos (hπ1 c)]
    have hfib : ∀ c c', π c = π c' → c' = c ∨ c' = c + e := by
      intro c c' h
      rw [hπval, hπval] at h
      rcases zmod2_cases (ψ c) with h0 | h0 <;> rcases zmod2_cases (ψ c') with h1 | h1 <;>
        simp only [h0, h1, if_true, if_false, zero_ne_one] at h
      all_goals first
        | exact Or.inl (add_right_cancel h).symm
        | (right; rw [h, add_assoc, v_add_self, add_zero])
        | (right; exact h.symm)
        | exact Or.inl h.symm
    have hπa : Aff3 π := aff3_add (aff3_add aff3_id (aff3_smul hψ e)) (aff3_const e (v_add_self _))
    have hc := core hF hu B B' hB hB' Q₀ J hQB hQB' hq E R hR a0 φ π hπa hπ1 hππ e hfib
    have fs1 := fiber_sum ψ e hshift π hπval g
    have fs2 := fiber_sum ψ e hshift π hπval (fun _ => 1)
    simp only [hcard] at fs2
    have : ∑ c, sgn (ip u (F (B (a0 + E (π c))))) * sgn (ip u (F (B' (a0 + E (π c))))) =
        ∑ c, g (π c) := rfl
    rw [this, fs1, abs_mul, abs_two] at hc
    rw [fs2] at hc
    linarith


lemma exists_E_R {d q r : ℕ} (J : Matrix (Fin r) (Fin d) (ZMod 2)) (hJ : J.rank = q) :
    ∃ (E : (Fin q → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
      (R : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2)), ∀ c, R (J *ᵥ E c) = c := by
  set f := J.mulVecLin
  have hW : Module.finrank (ZMod 2) (LinearMap.range f) = q := hJ
  let b := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.range f) hW
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let E := g ∘ₗ b.equivFun.symm.toLinearMap
  have hfE : ∀ c, f (E c) = ((b.equivFun.symm c : LinearMap.range f) : Fin r → ZMod 2) := by
    intro c
    have h1 : f.rangeRestrict (g (b.equivFun.symm c)) = b.equivFun.symm c := by
      rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    rw [← h1]; rfl
  have hker : LinearMap.ker (f ∘ₗ E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [LinearMap.comp_apply, hfE] at hc
    have : b.equivFun.symm c = 0 := Subtype.ext hc
    exact b.equivFun.symm.injective (by rw [this, map_zero])
  obtain ⟨R, hR⟩ := (f ∘ₗ E).exists_leftInverse_of_injective hker
  refine ⟨E, R, fun c => ?_⟩
  have := LinearMap.congr_fun hR c
  simpa [f] using this

end NMAffExt.LBP.LA3

open NMAffExt.LBP NMAffExt.LBP.LA3

theorem solution (n m k d q r : ℕ) (ε : ℝ) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hF : IsNMAffExtInv k ε F) (u : Fin m → ZMod 2) (hu : u ≠ 0)
    (B B' : (Fin d → ZMod 2) → (Fin n → ZMod 2))
    (hB : QuadExt.Main.IsAffineMap B) (hB' : QuadExt.Main.IsAffineMap B')
    (Q₀ : Matrix (Fin r) (Fin n) (ZMod 2)) (J : Matrix (Fin r) (Fin d) (ZMod 2))
    (hQ₀ : Q₀.rank = q) (hJ : J.rank = q) (hq : k + 1 ≤ q)
    (hQB : ∀ a, Q₀ *ᵥ B a = J *ᵥ a) (hQB' : ∀ a, Q₀ *ᵥ B' a = J *ᵥ a) :
    |avg (fun a : Fin d → ZMod 2 => sgn (ip u (F (B a))) * sgn (ip u (F (B' a)))) -
        avg (fun a : Fin d → ZMod 2 => if B a = B' a then (1 : ℝ) else 0)| ≤
      2 * ε * (1 - avg (fun a : Fin d → ZMod 2 => if B a = B' a then (1 : ℝ) else 0)) := by
  obtain ⟨E, R, hR⟩ := exists_E_R J hJ
  have hBa := aff3_of_isAffine B hB
  have hB'a := aff3_of_isAffine B' hB'
  set g : (Fin d → ZMod 2) → ℝ := fun a => sgn (ip u (F (B a))) * sgn (ip u (F (B' a))) with hg
  have hΔ : ∀ a, (B' a - B a = 0) ↔ B a = B' a := fun a => sub_eq_zero.trans eq_comm
  -- key inequality
  have key : |∑ a, (if B a = B' a then 0 else g a)| ≤
      2 * ε * ∑ a, (if B a = B' a then (0 : ℝ) else 1) := by
    have hS := total (fun a => B' a - B a) E g
    have hN := total (fun a => B' a - B a) E (fun _ => 1)
    simp only [hΔ] at hS hN
    have hK : (0 : ℝ) < 2 ^ q * 2 ^ (n - 1) := by positivity
    have eS : ∑ a, (if B a = B' a then 0 else 2 ^ (n - 1) * g a) =
        2 ^ (n - 1) * ∑ a, (if B a = B' a then 0 else g a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; split_ifs <;> simp
    have eN : ∑ a, (if B a = B' a then (0 : ℝ) else 2 ^ (n - 1) * 1) =
        2 ^ (n - 1) * ∑ a, (if B a = B' a then (0 : ℝ) else 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; split_ifs <;> simp
    rw [eS, ← mul_assoc] at hS
    rw [eN, ← mul_assoc] at hN
    have hbound : |(2 ^ q * 2 ^ (n - 1) : ℝ) * ∑ a, (if B a = B' a then 0 else g a)| ≤
        (2 ^ q * 2 ^ (n - 1) : ℝ) * (2 * ε * ∑ a, (if B a = B' a then (0 : ℝ) else 1)) := by
      rw [← hS, mul_left_comm, ← hN, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a0 _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
      exact piece hF hu B B' hBa hB'a Q₀ J hQB hQB' hq E R hR a0 φ
    rw [abs_mul, abs_of_pos hK] at hbound
    exact le_of_mul_le_mul_left hbound hK
  -- convert to averages
  unfold avg
  have hc : (0 : ℝ) < (Fintype.card (Fin d → ZMod 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set c := (Fintype.card (Fin d → ZMod 2) : ℝ) with hcdef
  have e1 : ∑ a, g a - ∑ a, (if B a = B' a then (1 : ℝ) else 0) =
      ∑ a, (if B a = B' a then 0 else g a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · simp only [hg]; rw [h, sgn_mul_self]; ring
    · ring
  have e2 : c - ∑ a, (if B a = B' a then (1 : ℝ) else 0) =
      ∑ a, (if B a = B' a then (0 : ℝ) else 1) := by
    have : c = ∑ _a : Fin d → ZMod 2, (1 : ℝ) := by simp [hcdef]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [← sub_div, e1, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  have : 2 * ε * (1 - (∑ a, (if B a = B' a then (1 : ℝ) else 0)) / c) * c =
      2 * ε * ∑ a, (if B a = B' a then (0 : ℝ) else 1) := by
    rw [← e2]; field_simp
  rw [this]
  exact key
