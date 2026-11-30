-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_5_1_robust
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:47.940237+00:00
-- url     : https://prove2.me/submissions/2d4c9d02-8905-4fd0-b57c-db77b4141664

import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Theorems.hex_31.hex_1d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_ext_res
import Theorems.hex_41.hex_ff.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_slot_x
import Theorems.hex_9e.hex_c5.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_tl_poly_wf
import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics
import Theorems.hex_56.hex_25.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_2
import Theorems.hex_f3.hex_9a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_3
set_option autoImplicit false

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem tlStep_length (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) :
    (tlStep π vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [tlStep]
  | cons g gs ih => simp [tlStep, ih]; omega

theorem tlStep_prefix (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) (i : ℕ) (hi : i < vals.length) :
    (tlStep π vals gs).getD i 0 = vals.getD i 0 := by
  induction gs generalizing vals with
  | nil => simp [tlStep]
  | cons g gs ih =>
    simp only [tlStep]
    rw [ih _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem tlStep_gate (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) (k : ℕ) (hk : k < gs.length)
    (hl : gs[k].l < vals.length + k) (hr : gs[k].r < vals.length + k) :
    (tlStep π vals gs).getD (vals.length + k) 0 =
      clip (gs[k].a * (tlStep π vals gs).getD gs[k].l 0 + gs[k].b * (tlStep π vals gs).getD gs[k].r 0 +
        gs[k].c + π (vals.length + k - 2)) := by
  induction gs generalizing vals k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero =>
      simp only [tlStep]
      simp only [List.getElem_cons_zero, Nat.add_zero] at hl hr ⊢
      rw [tlStep_prefix _ _ _ _ (by simp), tlStep_prefix _ _ _ _ (by simp; omega),
        tlStep_prefix _ _ _ _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_append_left hr]
    | succ k =>
      simp only [tlStep]
      simp only [List.getElem_cons_succ, List.length_cons] at hl hr hk ⊢
      have := ih (vals ++ [clip (g.a * vals.getD g.l 0 + g.b * vals.getD g.r 0 + g.c + π (vals.length - 2))])
        k (by omega) (by simp; omega) (by simp; omega)
      simp only [List.length_append, List.length_singleton] at this
      rw [show vals.length + (k + 1) = vals.length + 1 + k by omega]
      rw [this]

theorem tv_gate (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) (k : ℕ) (hk : k < gates.length)
    (hl : gates[k].l < k + 2) (hr : gates[k].r < k + 2) :
    tv gates π y (k + 2) = clip (gates[k].a * tv gates π y gates[k].l + gates[k].b * tv gates π y gates[k].r +
      gates[k].c + π k) := by
  have := tlStep_gate π [y 0, y 1] gates k hk (by simpa [Nat.add_comm] using hl) (by simpa [Nat.add_comm] using hr)
  simp only [List.length_cons, List.length_nil] at this
  unfold tv
  rw [show k + 2 = 0 + 1 + 1 + k by omega, this]
  simp only [show 0 + 1 + 1 + k - 2 = k by omega]

theorem tv_zero (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : tv gates π y 0 = y 0 := by
  unfold tv; rw [tlStep_prefix _ _ _ _ (by simp)]; simp

theorem tv_one (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : tv gates π y 1 = y 1 := by
  unfold tv; rw [tlStep_prefix _ _ _ _ (by simp)]; simp

theorem tlOutput_eq (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) :
    tlOutput gates π y = tv gates π y (gates.length + 1) := rfl

theorem clip_of (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : clip r = r := by
  unfold clip; rw [min_eq_right h1, max_eq_right h0]

theorem clip_lo (r : ℝ) (h : r ≤ 0) : clip r = 0 := by
  unfold clip; apply max_eq_left; exact le_trans (min_le_right _ _) h

theorem clip_hi (r : ℝ) (h : 1 ≤ r) : clip r = 1 := by
  unfold clip; rw [min_eq_left h]; norm_num

theorem clip_nonneg (r : ℝ) : 0 ≤ clip r := le_max_left _ _
theorem clip_le_one (r : ℝ) : clip r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
theorem clip_le_max (r : ℝ) : clip r ≤ max 0 r := max_le_max le_rfl (min_le_right _ _)
theorem clip_mono {r s : ℝ} (h : r ≤ s) : clip r ≤ clip s :=
  max_le_max le_rfl (min_le_min le_rfl h)
theorem le_clip (r : ℝ) (h : r ≤ 1) : r ≤ clip r := by
  unfold clip; rw [min_eq_right h]; exact le_max_right _ _

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC
theorem clip_eq' {r s : ℝ} (h : r = s) (h0 : 0 ≤ s) (h1 : s ≤ 1) : clip r = s := by
  rw [h]; exact clip_of s h0 h1
end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

open NetworkEquilibriumCLS.LinearNash

theorem XL_ge (n : ℕ) (hn : 1 ≤ n) : 2 ≤ XL n := by unfold XL; omega

theorem extGate_valid (n i si cb o : ℕ) (hi : i < 2) (hcb : 2 ≤ cb) :
    (extGate n i si cb o).l < cb + o ∧ (extGate n i si cb o).r < cb + o := by
  unfold extGate
  by_cases h0 : o = 0
  · subst h0; simp [mkG]; omega
  by_cases h1 : o = 1
  · subst h1; simp [mkG]; omega
  simp only [h0, h1, if_false]
  have hd := Nat.div_add_mod (o - 2) 6
  rcases (by omega : (o - 2) % 6 = 0 ∨ (o - 2) % 6 = 1 ∨ (o - 2) % 6 = 2 ∨ (o - 2) % 6 = 3 ∨
      (o - 2) % 6 = 4 ∨ (o - 2) % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, mkG] <;> omega

theorem wireGate_valid (n s0 s1 base w : ℕ) (hb : 2 ≤ base) :
    (wireGate n s0 s1 base w).l < base + 2 * XL n + 1 + w ∧
    (wireGate n s0 s1 base w).r < base + 2 * XL n + 1 + w := by
  unfold wireGate XL
  split_ifs <;> simp [mkG] <;> omega

theorem boolGate_valid (wb k : ℕ) (g : ConstrSOSP.Gate) (hg : match g with
    | .andG i j => i < k ∧ j < k
    | .orG i j => i < k ∧ j < k
    | .notG i => i < k) :
    (boolGate wb g).l < wb + k ∧ (boolGate wb g).r < wb + k := by
  cases g <;> simp_all [boolGate, mkG]

theorem dataGate_valid (n m i wb rv db : ℕ) (B : ConstrSOSP.Circuit) (o : ℕ) (hrv : rv < db)
    (hwb : ∀ k, wb + B.outs.getD k 0 < db) (hdb : 2 ≤ db) :
    (dataGate n m i wb rv db B o).l < db + o ∧ (dataGate n m i wb rv db B o).r < db + o := by
  unfold dataGate
  by_cases h0 : o = 0
  · subst h0; simp [mkG]; omega
  by_cases h1 : o = 1
  · subst h1; simp [mkG]
  simp only [h0, h1, if_false]
  have hd := Nat.div_add_mod (o - 2) 3
  rcases (by omega : (o - 2) % 3 = 0 ∨ (o - 2) % 3 = 1 ∨ (o - 2) % 3 = 2) with h | h | h <;>
    simp [h, mkG]
  · have := hwb (((1 + 2 * i + (o - 2) / 3 % 2) * m + (o - 2) / 3 / 2))
    rw [List.getD_eq_getElem?_getD] at this; omega
  · have := hwb (((1 + 2 * i + (o - 2) / 3 % 2) * m + (o - 2) / 3 / 2))
    rw [List.getD_eq_getElem?_getD] at this; omega
  · omega

theorem outs_lt (B : ConstrSOSP.Circuit) (hB : B.WF) (k : ℕ) : B.outs.getD k 0 < B.n + B.gates.length ∨
    B.outs.getD k 0 = 0 := by
  rcases lt_or_ge k B.outs.length with h | h
  · left; rw [List.getD_eq_getElem _ _ h]; exact hB.2.2 _ (List.getElem_mem h)
  · right; rw [List.getD_eq_default _ _ h]

theorem pieceGate_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (base p : ℕ) (hp : p < m + 20)
    (hwb : ∀ k, base + W0 n + B.outs.getD k 0 < base + P0 n m B) (hX : 2 ≤ XL n) :
    (pieceGate n m Γ B base p).l < base + P0 n m B + p ∧
    (pieceGate n m Γ B base p).r < base + P0 n m B + p := by
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hw := hwb (p - 1)
  rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p ≤ m) ∨ p = m + 1 ∨ p = m + 2 ∨ p = m + 3 ∨ p = m + 4 ∨
    p = m + 5 ∨ p = m + 6 ∨ (m + 7 ≤ p ∧ p ≤ m + 10) ∨ p = m + 11 ∨ p = m + 12 ∨ p = m + 13 ∨
    p = m + 14 ∨ p = m + 15 ∨ p = m + 16 ∨ p = m + 17 ∨ p = m + 18 ∨ p = m + 19) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [pieceGate, if_pos, if_neg, mkG] <;> omega

theorem slotGate_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (σ o : ℕ) (ho : o < SL n m B) :
    (slotGate n m Γ B σ o).l < 2 + σ * SL n m B + o ∧ (slotGate n m Γ B σ o).r < 2 + σ * SL n m B + o := by
  have hX := XL_ge n hn
  unfold slotGate
  simp only
  generalize hb : 2 + σ * SL n m B = b
  have hb2 : 2 ≤ b := by omega
  have hSL : SL n m B = P0 n m B + m + 20 := rfl
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hwb : ∀ k, b + W0 n + B.outs.getD k 0 < b + D0 n B := by
    intro k; rcases outs_lt B hB k with h | h <;> omega
  by_cases hE : o < 2 * XL n
  · simp only [hE, if_true]
    have hdm : o / XL n * XL n + o % XL n = o := Nat.div_add_mod' o (XL n)
    have hlt : o / XL n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have := extGate_valid n (o / XL n) (if o / XL n = 0 then σ % 2 else σ / 2) (b + o / XL n * XL n)
      (o % XL n) hlt (by omega)
    omega
  simp only [hE, if_false]
  by_cases hB0 : o = 2 * XL n
  · simp only [hB0, if_true, mkG]; omega
  simp only [hB0, if_false]
  by_cases hw : o < W0 n + B.n
  · simp only [hw, if_true]
    have := wireGate_valid n (σ % 2) (σ / 2) b (o - W0 n) hb2
    omega
  simp only [hw, if_false]
  by_cases hg : o < D0 n B
  · simp only [hg, if_true]
    have hk : o - W0 n - B.n < B.gates.length := by omega
    rw [List.getD_eq_getElem _ _ hk]
    have hv := hB.1 _ hk
    have := boolGate_valid (b + W0 n) (B.n + (o - W0 n - B.n)) _ hv
    omega
  simp only [hg, if_false]
  by_cases hd : o < P0 n m B
  · simp only [hd, if_true]
    have hdm : (o - D0 n B) / (6 * m + 2) * (6 * m + 2) + (o - D0 n B) % (6 * m + 2) = o - D0 n B :=
      Nat.div_add_mod' _ _
    have hlt : (o - D0 n B) / (6 * m + 2) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hi : (o - D0 n B) / (6 * m + 2) = 0 ∨ (o - D0 n B) / (6 * m + 2) = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt)
    have := dataGate_valid n m ((o - D0 n B) / (6 * m + 2)) (b + W0 n)
      (b + (o - D0 n B) / (6 * m + 2) * XL n + XL n - 1)
      (b + D0 n B + (o - D0 n B) / (6 * m + 2) * (6 * m + 2)) B ((o - D0 n B) % (6 * m + 2))
      (by rcases hi with h | h <;> simp only [h, zero_mul, one_mul, add_zero] <;> omega)
      (fun k => by have := hwb k; omega) (by omega)
    omega
  simp only [hd, if_false]
  have hp : o - P0 n m B < m + 20 := by omega
  have hwb' := hwb (o - P0 n m B - 1)
  have := pieceGate_valid n m Γ B b (o - P0 n m B) hp (fun k => by have := hwb k; omega) (by omega)
  omega

theorem finalGate_valid (L f : ℕ) (hL : 1 ≤ L) (hf : f < 6) :
    (finalGate L f).l < 2 + 4 * L + f ∧ (finalGate L f).r < 2 + 4 * L + f := by
  unfold finalGate
  have h1 : 1 * L ≤ 4 * L := by omega
  have h2 : 2 * L ≤ 4 * L := by omega
  have h3 : 3 * L ≤ 4 * L := by omega
  split_ifs <;> simp [mkG] <;> omega

theorem SL_pos (n m : ℕ) (B : ConstrSOSP.Circuit) : 1 ≤ SL n m B := by unfold SL; omega

theorem gateAt_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n) (k : ℕ)
    (hk : k < 4 * SL n m B + 6) :
    (gateAt n m Γ B k).l < k + 2 ∧ (gateAt n m Γ B k).r < k + 2 := by
  unfold gateAt
  have hL := SL_pos n m B
  split_ifs with h
  · have hdm : k / SL n m B * SL n m B + k % SL n m B = k := Nat.div_add_mod' _ _
    have := slotGate_valid n m Γ B hB hn hBn (k / SL n m B) (k % SL n m B) (Nat.mod_lt _ (by omega))
    have e : k / SL n m B * SL n m B = (k / SL n m B) * SL n m B := rfl
    constructor <;> nlinarith [this.1, this.2]
  · have := finalGate_valid (SL n m B) (k - 4 * SL n m B) hL (by omega)
    omega

theorem tlBuild_length (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) :
    (tlBuild n m Γ B).length = 4 * SL n m B + 6 := by simp [tlBuild]

theorem tlBuild_get (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (k : ℕ) (hk : k < (tlBuild n m Γ B).length) :
    (tlBuild n m Γ B)[k] = gateAt n m Γ B k := by simp [tlBuild]

theorem tlBuild_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n) :
    TLValid (tlBuild n m Γ B) := by
  refine ⟨?_, fun k hk => ?_⟩
  · intro h; have := congrArg List.length h; rw [tlBuild_length] at this; simp at this
  · rw [tlBuild_get]; rw [tlBuild_length] at hk; exact gateAt_valid n m Γ B hB hn hBn k hk

end NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem tv_slot (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (σ : ℕ) (hσ : σ < 4) (o : ℕ) (ho : o < SL n m B) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + o) =
      clip ((slotGate n m Γ B σ o).a * tv (tlBuild n m Γ B) π y (slotGate n m Γ B σ o).l +
        (slotGate n m Γ B σ o).b * tv (tlBuild n m Γ B) π y (slotGate n m Γ B σ o).r +
        (slotGate n m Γ B σ o).c + π (σ * SL n m B + o)) := by
  have hL := SL_pos n m B
  have hk : σ * SL n m B + o < (tlBuild n m Γ B).length := by
    rw [tlBuild_length]; nlinarith
  have hv := (tlBuild_valid n m Γ B hB hn hBn).2 _ hk
  have := tv_gate (tlBuild n m Γ B) π y _ hk hv.1 hv.2
  rw [tlBuild_get] at this
  have hg : gateAt n m Γ B (σ * SL n m B + o) = slotGate n m Γ B σ o := by
    unfold gateAt
    rw [if_pos (by nlinarith)]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt ho, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  rw [hg] at this
  rw [show 2 + σ * SL n m B + o = σ * SL n m B + o + 2 by ring, this]

theorem tv_final (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (f : ℕ) (hf : f < 6) :
    tv (tlBuild n m Γ B) π y (2 + 4 * SL n m B + f) =
      clip ((finalGate (SL n m B) f).a * tv (tlBuild n m Γ B) π y (finalGate (SL n m B) f).l +
        (finalGate (SL n m B) f).b * tv (tlBuild n m Γ B) π y (finalGate (SL n m B) f).r +
        (finalGate (SL n m B) f).c + π (4 * SL n m B + f)) := by
  have hk : 4 * SL n m B + f < (tlBuild n m Γ B).length := by rw [tlBuild_length]; omega
  have hv := (tlBuild_valid n m Γ B hB hn hBn).2 _ hk
  have := tv_gate (tlBuild n m Γ B) π y _ hk hv.1 hv.2
  rw [tlBuild_get] at this
  have hg : gateAt n m Γ B (4 * SL n m B + f) = finalGate (SL n m B) f := by
    unfold gateAt; rw [if_neg (by omega)]; congr 1; omega
  rw [hg] at this
  rw [show 2 + 4 * SL n m B + f = 4 * SL n m B + f + 2 by ring, this]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem cfr_abs (e : ℕ) : |cfr e| = 1 / 2 ^ (e / 2 + 1) := by
  unfold cfr; split_ifs <;> simp [abs_div]

theorem Tsum_even (k : ℕ) : ∑ e' ∈ Finset.range (2 * k), (1 : ℝ) / 2 ^ (e' / 2 + 1) = 2 - 2 / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    field_simp; ring

theorem Tsum_le (e : ℕ) : ∑ e' ∈ Finset.range e, (1 : ℝ) / 2 ^ (e' / 2 + 1) ≤ 2 := by
  calc ∑ e' ∈ Finset.range e, (1 : ℝ) / 2 ^ (e' / 2 + 1)
      ≤ ∑ e' ∈ Finset.range (2 * e), (1 : ℝ) / 2 ^ (e' / 2 + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = 2 - 2 / 2 ^ e := Tsum_even e
    _ ≤ 2 := by have : (0:ℝ) ≤ 2 / 2 ^ e := by positivity
                linarith

theorem bv_nn (b : Bool) : 0 ≤ bv b := by cases b <;> simp [bv]
theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

theorem partial_bound (b : ℕ → Bool) (e : ℕ) :
    |∑ e' ∈ Finset.range e, cfr e' * bv (b e')| ≤ 2 := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun e' _ => ?_) (Tsum_le e))
  rw [abs_mul, cfr_abs, abs_of_nonneg (bv_nn _)]
  have := bv_le (b e')
  have : (0:ℝ) ≤ 1 / 2 ^ (e' / 2 + 1) := by positivity
  nlinarith

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem abs_le_of {x c : ℝ} (h1 : -c ≤ x) (h2 : x ≤ c) : |x| ≤ c := abs_le.mpr ⟨h1, h2⟩

theorem abs_mul_le' {G y c d : ℝ} (hG : |G| ≤ c) (hy : |y| ≤ d) (hc : 0 ≤ c) : |G * y| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul hG hy (abs_nonneg _) hc

theorem le_of_mul_le' {k m δ : ℝ} (hk : k ≤ m + 2) (hδ0 : 0 ≤ δ) (h : (m + 2) * δ ≤ 1 / 1000) :
    k * δ ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right hk hδ0) h

theorem four_div_le {N : ℝ} (hN : 1 ≤ N) : 4 / N ≤ 4 := by
  rw [div_le_iff₀ (by linarith)]; linarith

theorem frac_small {G R N : ℝ} (hG : |G| ≤ 1 / 100) (hR : 0 ≤ R ∧ R ≤ 1) (hN : 1 ≤ N) :
    |G * (2 * R - 1) / N| ≤ 1 / 100 := by
  have hNp : 0 < N := by linarith
  rw [abs_div, abs_of_pos hNp, div_le_iff₀ hNp]
  have : |2 * R - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have := abs_mul_le' hG this (by norm_num)
  linarith

theorem muv_bound (π : ℕ → ℝ) (Q : ℕ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (i : Fin 5) : |muv π Q i| ≤ 12 * δ := by
  have hp := fun k => abs_le.mp (hπ k)
  fin_cases i <;> apply abs_le_of <;> simp [muv] <;>
    linarith [hp (Q + 4), hp (Q + 5), hp (Q + 6), hp (Q + 7), hp (Q + 8), hp (Q + 9), hp (Q + 10),
      hp (Q + 11), hp (Q + 12), hp (Q + 13), hp (Q + 14), hp (Q + 15), hp (Q + 16)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem CS_bound (db : ℕ) (b : ℕ → Bool) (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (e : ℕ) :
    |CS db b π e| ≤ (3 * e + 1) * δ := by
  have hp := fun k => abs_le.mp (hπ k)
  induction e with
  | zero => simp [CS]; exact hπ _
  | succ e ih =>
    have h : CS db b π (e + 1) = CS db b π e +
        (cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)) + π (db + 3 * e + 2)) := by
      simp only [CS, Finset.sum_range_succ]; ring
    rw [h]
    have hc := cfr_abs e
    have hc' : |cfr e| ≤ 1 := by
      rw [hc]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h1 : |bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)| ≤ 2 * δ := by
      have := bv_nn (b e); have := bv_le (b e)
      apply abs_le.mpr; constructor <;> nlinarith [hp (db + 3 * e), hp (db + 3 * e + 1)]
    have h2 : |cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1))| ≤ 2 * δ := by
      rw [abs_mul]; have := abs_nonneg (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)); nlinarith
    have := abs_le.mp ih; have := abs_le.mp h2
    apply abs_le.mpr; push_cast; constructor <;> linarith [hp (db + 3 * e + 2)]

theorem sum_pi_bound (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (P m : ℕ) :
    |∑ k ∈ Finset.range m, π (P + k - 1)| ≤ m * δ := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun k _ => hπ (P + k - 1))) ?_
  simp

theorem N_facts (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) ≤ 2 ^ n - 1 ∧ (2 : ℝ) ^ (n - 1) ≤ 2 ^ n - 1 ∧
    (2 : ℝ) ^ (n + 2) ≤ 8 * (2 ^ n - 1) := by
  have h1 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h2 : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [pow_add, h1]; nlinarith

theorem kap_bound (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (hΓ : 0 ≤ Γ) (B : ConstrSOSP.Circuit) (π : ℕ → ℝ)
    (base : ℕ) (E0 E1 c δ θ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hE0 : |E0| ≤ n * δ) (hE1 : |E1| ≤ n * δ)
    (hc : |c| ≤ 4 * δ) (hG : ∀ q i, |circG n m B q i| ≤ 1 / 100)
    (hδ2 : (8 * Γ * n + 200 * (n + m + 10)) * δ ≤ θ) (q : GQ n) (d : Fin 5) :
    |kap n m Γ B π base E0 E1 c q d| ≤ θ := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  obtain ⟨N1, N2, N3⟩ := N_facts n hn
  have hp := fun k => abs_le.mp (hπ k)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hgc : ∀ (G E : ℝ) (k : ℕ), |G| ≤ 1 / 100 → |E| ≤ n * δ →
      |4 / (2 ^ n - 1) * (G * (2 ^ (n - 1) * E + π k))| ≤ 4 / 100 * (n * δ + δ) := by
    intro G E k hG' hE'
    have h4 : 4 / (2 ^ n - 1) * 2 ^ (n - 1) ≤ (4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    have h4' : 4 / (2 ^ n - 1) ≤ (4 : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpos : (0 : ℝ) ≤ 4 / (2 ^ n - 1) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpos]
    have hx : |2 ^ (n - 1) * E + π k| ≤ 2 ^ (n - 1) * (n * δ) + δ := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ (hπ k))
      rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hE' (by positivity)
    calc 4 / (2 ^ n - 1) * (|G| * |2 ^ (n - 1) * E + π k|)
        ≤ 4 / (2 ^ n - 1) * (1 / 100 * (2 ^ (n - 1) * (n * δ) + δ)) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          exact mul_le_mul hG' hx (abs_nonneg _) (by norm_num)
      _ = 1 / 100 * ((4 / (2 ^ n - 1) * 2 ^ (n - 1)) * (n * δ) + 4 / (2 ^ n - 1) * δ) := by ring
      _ ≤ 1 / 100 * (4 * (n * δ) + 4 * δ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_right h4 (by positivity))
            (mul_le_mul_of_nonneg_right h4' hδ)
      _ = 4 / 100 * (n * δ + δ) := by ring
  have hcs : ∀ (db : ℕ) (b : ℕ → Bool), |4 / (2 ^ n - 1) * CS db b π (2 * m)| ≤ 4 * ((6 * m + 1) * δ) := by
    intro db b
    have h4' : 4 / (2 ^ n - 1) ≤ (4 : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpos : (0 : ℝ) ≤ 4 / (2 ^ n - 1) := by positivity
    rw [abs_mul, abs_of_nonneg hpos]
    have := CS_bound db b π δ hπ (2 * m); push_cast at this
    exact mul_le_mul h4' (by linarith) (abs_nonneg _) (by norm_num)
  have hC : |kapC n m B π base E0 E1 q| ≤ (2 * n + 98 * m + 23) * δ := by
    unfold kapC
    have a1 := abs_le.mp (hgc _ E0 (base + D0 n B - 2) (hG q 0) hE0)
    have a2 := abs_le.mp (hgc _ E1 (base + D0 n B + (6 * m + 2) - 2) (hG q 1) hE1)
    have a3 := abs_le.mp (hcs (base + D0 n B) (dbit n m B q 0))
    have a4 := abs_le.mp (hcs (base + D0 n B + (6 * m + 2)) (dbit n m B q 1))
    have a5 := abs_le.mp (sum_pi_bound π δ hπ (base + P0 n m B) m)
    have e : 4 / (2 ^ n - 1) * (circG n m B q 0 * (2 ^ (n - 1) * E0 + π (base + D0 n B - 2)) +
        CS (base + D0 n B) (dbit n m B q 0) π (2 * m) +
        circG n m B q 1 * (2 ^ (n - 1) * E1 + π (base + D0 n B + (6 * m + 2) - 2)) +
        CS (base + D0 n B + (6 * m + 2)) (dbit n m B q 1) π (2 * m)) =
        4 / (2 ^ n - 1) * (circG n m B q 0 * (2 ^ (n - 1) * E0 + π (base + D0 n B - 2))) +
        4 / (2 ^ n - 1) * CS (base + D0 n B) (dbit n m B q 0) π (2 * m) +
        4 / (2 ^ n - 1) * (circG n m B q 1 * (2 ^ (n - 1) * E1 + π (base + D0 n B + (6 * m + 2) - 2))) +
        4 / (2 ^ n - 1) * CS (base + D0 n B + (6 * m + 2)) (dbit n m B q 1) π (2 * m) := by ring
    rw [e]
    apply abs_le.mpr; constructor <;>
      nlinarith [hp (base + P0 n m B - 2), hp (base + P0 n m B + m - 1)]
  have hS : |stOff n Γ π (base + P0 n m B + m) E0 E1 d| ≤ 8 * Γ * n * δ + δ := by
    have hg : 0 ≤ Γ * 2 ^ (n + 2) / (2 ^ n - 1) ∧ Γ * 2 ^ (n + 2) / (2 ^ n - 1) ≤ 8 * Γ := by
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    have hgE : ∀ E : ℝ, |E| ≤ n * δ → |Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E| ≤ 8 * Γ * n * δ := by
      intro E hE
      rw [abs_mul, abs_of_nonneg hg.1]
      calc _ ≤ 8 * Γ * (n * δ) := mul_le_mul hg.2 hE (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have b0 := abs_le.mp (hgE E0 hE0); have b1 := abs_le.mp (hgE E1 hE1)
    have hΓnδ : 0 ≤ 8 * Γ * n * δ := by positivity
    have q0 := hp (base + P0 n m B + m); have q1 := hp (base + P0 n m B + m + 1)
    have q2 := hp (base + P0 n m B + m + 2); have q3 := hp (base + P0 n m B + m + 3)
    fin_cases d <;> simp only [stOff, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceFinMk]
    · simp; positivity
    all_goals (apply abs_le.mpr; constructor <;> linarith)
  have hM := abs_le.mp (muv_bound π (base + P0 n m B + m) δ hπ d)
  have hC' := abs_le.mp hC; have hS' := abs_le.mp hS; have hc' := abs_le.mp hc
  unfold kap
  apply abs_le.mpr; constructor <;>
    nlinarith [hp (base + P0 n m B + m + 17)]

theorem gp0 (N : ℕ) (q : Fin (N + 1) × Fin (N + 1)) : gridPt N q 0 = ((q.1.val : ℕ) : ℝ) / (N : ℝ) := by
  simp [gridPt]
theorem gp1 (N : ℕ) (q : Fin (N + 1) × Fin (N + 1)) : gridPt N q 1 = ((q.2.val : ℕ) : ℝ) / (N : ℝ) := by
  simp [gridPt]

theorem Ncast (n : ℕ) : (((2 ^ n - 1 : ℕ)) : ℝ) = 2 ^ n - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; simp

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem max_gadget (u v π1 π2 : ℝ) (hu : 0 ≤ u ∧ u ≤ 9 / 10) (hv : 0 ≤ v ∧ v ≤ 9 / 10)
    (h1 : |π1| ≤ 1 / 1000) :
    clip (1 * u + 1 * clip (1 * v + (-1) * u + 0 + π1) + 0 + π2) = clip (max u (v + π1) + π2) := by
  have a1 := abs_le.mp h1
  by_cases h : v - u + π1 ≤ 0
  · rw [clip_lo (1 * v + (-1) * u + 0 + π1) (by linarith), max_eq_left (by linarith)]; congr 1; ring
  · push Not at h
    rw [clip_eq' (r := 1 * v + (-1) * u + 0 + π1) (s := v - u + π1) (by ring) h.le (by linarith),
      max_eq_right (by linarith)]
    congr 1; ring

theorem max_add_le' {x y c t : ℝ} (hx : x + c ≤ t) (hy : y + c ≤ t) : max x y + c ≤ t := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

def fsh (p : ℕ → ℝ) : Fin 4 → ℝ :=
  ![p 1 + p 3 + p 5, p 0 + p 1 + p 3 + p 5, p 2 + p 3 + p 5, p 4 + p 5]

theorem final_max (V : ℕ → ℝ) (F : ℕ) (O : Fin 4 → ℕ) (p : ℕ → ℝ) (hp : ∀ k, |p k| ≤ 1 / 1000)
    (h0 : V F = clip (1 * V (O 1) + (-1) * V (O 0) + 0 + p 0))
    (h1 : V (F + 1) = clip (1 * V (O 0) + 1 * V F + 0 + p 1))
    (h2 : V (F + 2) = clip (1 * V (O 2) + (-1) * V (F + 1) + 0 + p 2))
    (h3 : V (F + 3) = clip (1 * V (F + 1) + 1 * V (F + 2) + 0 + p 3))
    (h4 : V (F + 4) = clip (1 * V (O 3) + (-1) * V (F + 3) + 0 + p 4))
    (h5 : V (F + 5) = clip (1 * V (F + 3) + 1 * V (F + 4) + 0 + p 5))
    (hO : ∀ s, 0 ≤ V (O s)) (M : ℝ) (hM : 1 / 3 ≤ M ∧ M ≤ 2 / 3)
    (hup : ∀ s, V (O s) + fsh p s ≤ M) (hwin : ∃ s, V (O s) + fsh p s = M) :
    V (F + 5) = M := by
  have pp := fun k => abs_le.mp (hp k)
  have u0 := hup 0; have u1 := hup 1; have u2 := hup 2; have u3 := hup 3
  simp only [fsh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at u0 u1 u2 u3
  have o0 := hO 0; have o1 := hO 1; have o2 := hO 2; have o3 := hO 3
  have T1 : V (F + 1) = clip (max (V (O 0)) (V (O 1) + p 0) + p 1) := by
    rw [h1, h0]
    exact max_gadget _ _ _ _ ⟨o0, by linarith [pp 1, pp 3, pp 5]⟩
      ⟨o1, by linarith [pp 0, pp 1, pp 3, pp 5]⟩ (hp 0)
  have T1u : V (F + 1) ≤ M - p 3 - p 5 := by
    rw [T1, ← clip_of (M - p 3 - p 5) (by linarith [pp 3, pp 5]) (by linarith [pp 3, pp 5])]
    exact clip_mono (max_add_le' (by linarith) (by linarith))
  have T1n := clip_nonneg (max (V (O 0)) (V (O 1) + p 0) + p 1); rw [← T1] at T1n
  have T2 : V (F + 3) = clip (max (V (F + 1)) (V (O 2) + p 2) + p 3) := by
    rw [h3, h2]
    exact max_gadget _ _ _ _ ⟨T1n, by linarith [pp 3, pp 5]⟩ ⟨o2, by linarith [pp 2, pp 3, pp 5]⟩ (hp 2)
  have T2u : V (F + 3) ≤ M - p 5 := by
    rw [T2, ← clip_of (M - p 5) (by linarith [pp 5]) (by linarith [pp 5])]
    exact clip_mono (max_add_le' (by linarith) (by linarith))
  have T2n := clip_nonneg (max (V (F + 1)) (V (O 2) + p 2) + p 3); rw [← T2] at T2n
  have T3 : V (F + 5) = clip (max (V (F + 3)) (V (O 3) + p 4) + p 5) := by
    rw [h5, h4]
    exact max_gadget _ _ _ _ ⟨T2n, by linarith [pp 5]⟩ ⟨o3, by linarith [pp 4, pp 5]⟩ (hp 4)
  apply le_antisymm
  · rw [T3, ← clip_of M (by linarith) (by linarith)]
    exact clip_mono (max_add_le' (by linarith) (by linarith))
  · obtain ⟨s, hs⟩ := hwin
    have L1 : (s = 0 ∨ s = 1) → M - p 3 - p 5 ≤ V (F + 1) := by
      intro hs01
      rw [T1, ← clip_of (M - p 3 - p 5) (by linarith [pp 3, pp 5]) (by linarith [pp 3, pp 5])]
      apply clip_mono
      rcases hs01 with rfl | rfl
      · simp [fsh] at hs; linarith [le_max_left (V (O 0)) (V (O 1) + p 0)]
      · simp [fsh] at hs; linarith [le_max_right (V (O 0)) (V (O 1) + p 0)]
    have L2 : s ≠ 3 → M - p 5 ≤ V (F + 3) := by
      intro hs3
      rw [T2, ← clip_of (M - p 5) (by linarith [pp 5]) (by linarith [pp 5])]
      apply clip_mono
      by_cases h2' : s = 2
      · subst h2'; simp [fsh] at hs; linarith [le_max_right (V (F + 1)) (V (O 2) + p 2)]
      · have := L1 (by fin_cases s <;> simp_all)
        linarith [le_max_left (V (F + 1)) (V (O 2) + p 2)]
    rw [T3, ← clip_of M (by linarith) (by linarith)]
    apply clip_mono
    by_cases h3' : s = 3
    · subst h3'; simp [fsh] at hs; linarith [le_max_right (V (F + 3)) (V (O 3) + p 4)]
    · have := L2 h3'; linarith [le_max_left (V (F + 3)) (V (O 3) + p 4)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem delta_facts (n m : ℕ) (Γ δ' : ℚ) (hΓ : 0 ≤ Γ) (hδ' : 0 < δ') :
    0 < tlDelta n m Γ δ' ∧
    2 ^ (n + 7) * ((n + m + 10) * tlDelta n m Γ δ') ≤ 1 / 1000 ∧
    (8 * Γ * n + 200 * (n + m + 10)) * tlDelta n m Γ δ' ≤ min δ' (1 / 1000) / 1000 := by
  have hμ : 0 < min δ' (1 / 1000) := lt_min hδ' (by norm_num)
  have hμ1 : min δ' (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
  have hnum : Γ ≤ |(Γ.num : ℚ)| := by
    have h := Rat.mul_den_eq_num Γ
    have hd : (1 : ℚ) ≤ Γ.den := by exact_mod_cast Γ.den_pos
    rw [← h, abs_of_nonneg (by positivity)]; nlinarith
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hDdef : tlDelta n m Γ δ' = min δ' (1 / 1000) / (2 ^ (n + 20) * ((n + m + 10) * (|(Γ.num : ℚ)| + 1))) := by
    unfold tlDelta; push_cast; ring
  rw [hDdef]
  have ha0 : 0 ≤ |(Γ.num : ℚ)| := abs_nonneg _
  generalize |(Γ.num : ℚ)| = a at hnum ha0 ⊢
  generalize min δ' (1 / 1000) = μ at hμ hμ1 ⊢
  have hP : (0 : ℚ) < 2 ^ (n + 20) := pow_pos (by norm_num) _
  have hY0 : (0 : ℚ) < (n + m + 10) * (a + 1) := mul_pos (by linarith) (by linarith)
  set Y : ℚ := (n + m + 10) * (a + 1) with hY
  set D := μ / (2 ^ (n + 20) * Y) with hD
  have hDY : D * Y * 2 ^ (n + 20) = μ := by rw [hD]; field_simp
  have hD0 : 0 < D := div_pos hμ (mul_pos hP hY0)
  refine ⟨hD0, ?_, ?_⟩
  · have h2 : (2 : ℚ) ^ (n + 20) = 2 ^ (n + 7) * 8192 := by
      rw [show n + 20 = (n + 7) + 13 by ring, pow_add]; norm_num
    have hY1 : (n + m + 10 : ℚ) ≤ Y := by rw [hY]; nlinarith
    have h27 : (0 : ℚ) < 2 ^ (n + 7) := pow_pos (by norm_num) _
    rw [h2] at hDY
    have : 2 ^ (n + 7) * ((n + m + 10) * D) ≤ 2 ^ (n + 7) * (Y * D) := by
      apply mul_le_mul_of_nonneg_left _ h27.le; nlinarith
    nlinarith
  · have hA : 8 * Γ * n + 200 * (n + m + 10) ≤ 208 * Y := by rw [hY]; nlinarith
    have h20 : (1048576 : ℚ) ≤ 2 ^ (n + 20) := by
      calc (1048576 : ℚ) = 2 ^ 20 := by norm_num
        _ ≤ 2 ^ (n + 20) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (8 * Γ * n + 200 * (n + m + 10)) * D ≤ 208 * Y * D := mul_le_mul_of_nonneg_right hA hD0.le
    have h3 : 0 ≤ Y * D := (mul_pos hY0 hD0).le
    nlinarith

theorem fsh_bound (p : ℕ → ℝ) (δ : ℝ) (hp : ∀ k, |p k| ≤ δ) (s : Fin 4) : |fsh p s| ≤ 4 * δ := by
  have h := fun k => abs_le.mp (hp k)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  fin_cases s <;> simp only [fsh, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk] <;>
    apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 4000000 in
theorem robust_sem (n m : ℕ) (Γ δ' : ℚ) (B : ConstrSOSP.Circuit) (hn : 1 ≤ n) (hB : B.WF)
    (h2n : 2 * n ≤ B.n) (h5m : 5 * m ≤ B.n) (hΓ : 12 * ((2 : ℚ) ^ n - 1) ≤ Γ) (hδ' : 0 < δ')
    (hA : ∀ q, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55)
    (hG : ∀ q i, -0.01 ≤ circG n m B q i ∧ circG n m B q i ≤ 0.01)
    (π : ℕ → ℝ) (hπ : ∀ k, |π k| ≤ ((tlDelta n m Γ δ' : ℚ) : ℝ)) :
    ∃ A : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1) → Fin 5 → ℝ,
      (∀ q i, |A q i - circA n m B q| ≤ (δ' : ℝ)) ∧
      ∀ x : Fin 2 → ℝ, InCube x → tlOutput (tlBuild n m Γ B) π x = mesaMax (2 ^ n - 1) Γ A (circG n m B) x := by
  have hpow1 : (1 : ℚ) ≤ 2 ^ n - 1 := by
    have : (2 : ℚ) ≤ 2 ^ n := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  obtain ⟨hD0, hD1, hD2⟩ := delta_facts n m Γ δ' hΓ0 hδ'
  set δ : ℝ := ((tlDelta n m Γ δ' : ℚ) : ℝ) with hδdef
  set θ : ℝ := ((min δ' (1 / 1000) / 1000 : ℚ) : ℝ) with hθdef
  have hδ1 : 2 ^ (n + 7) * ((n + m + 10) * δ) ≤ 1 / 1000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hD1; push_cast at h; rw [hδdef]; exact h
  have hδ2 : (8 * (Γ : ℝ) * n + 200 * (n + m + 10)) * δ ≤ θ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hD2; push_cast at h; rw [hδdef, hθdef]; push_cast; exact h
  have hθ1 : θ ≤ 1 / 1000 := by
    rw [hθdef]; have : min δ' (1 / 1000) / 1000 ≤ (1 / 1000 : ℚ) := by
      have := min_le_right δ' (1 / 1000); have := (lt_min hδ' (by norm_num : (0:ℚ) < 1 / 1000)).le; linarith
    have h := (Rat.cast_le (K := ℝ)).mpr this; push_cast at h ⊢; exact h
  have hθδ : θ ≤ δ' := by
    rw [hθdef]; have : min δ' (1 / 1000) / 1000 ≤ δ' := by
      have := min_le_left δ' (1 / 1000); have := (lt_min hδ' (by norm_num : (0:ℚ) < 1 / 1000)).le; linarith
    have h := (Rat.cast_le (K := ℝ)).mpr this; push_cast at h ⊢; exact h
  have hδ0 : (0 : ℝ) < δ := by rw [hδdef]; exact_mod_cast hD0
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h27 : (1 : ℝ) ≤ 2 ^ (n + 7) := one_le_pow₀ (by norm_num)
  have hδs : δ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right h27 (by positivity : (0:ℝ) ≤ (n + m + 10) * δ); nlinarith
  have hKδ : 2 ^ (n + 7) * (n * δ) ≤ 1 / 1000 := by
    have : (n : ℝ) * δ ≤ (n + m + 10) * δ := by nlinarith
    nlinarith
  have hΓr : (0 : ℝ) ≤ Γ := by exact_mod_cast hΓ0
  have hBn : 1 ≤ B.n := by omega
  have hG' : ∀ q i, |circG n m B q i| ≤ 1 / 100 := by
    intro q i; have := hG q i; apply abs_le.mpr; constructor <;> norm_num at this ⊢ <;> linarith
  have hex : ∀ σ : Fin 4, ∃ E : ℝ × ℝ, |E.1| ≤ n * δ ∧ |E.2| ≤ n * δ ∧
      ExtRes n 0 ((σ.val % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ.val * SL n m B) δ E.1 ∧
      ExtRes n 1 ((σ.val / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v)
        (2 + σ.val * SL n m B + XL n) δ E.2 := by
    intro σ
    obtain ⟨E0, E1, h⟩ := ext_res n m Γ B hB hn hBn π δ hπ hδs hKδ σ.val σ.isLt
    exact ⟨(E0, E1), h⟩
  choose Ef hEf using hex
  set p : ℕ → ℝ := fun k => π (4 * SL n m B + k) with hpdef
  have hpδ : ∀ k, |p k| ≤ δ := fun k => hπ _
  have hp1 : ∀ k, |p k| ≤ 1 / 1000 := fun k => le_trans (hπ _) hδs
  set sof : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1) → Fin 4 :=
    fun q => ⟨q.1.val % 2 + 2 * (q.2.val % 2), by omega⟩ with hsof
  set A : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1) → Fin 5 → ℝ := fun q d =>
    circA n m B q + kap n m Γ B π (2 + (sof q).val * SL n m B) (Ef (sof q)).1 (Ef (sof q)).2 (fsh p (sof q)) q d
    with hAdef
  have hκ : ∀ q d, |A q d - circA n m B q| ≤ θ := by
    intro q d
    rw [hAdef]; simp only [add_sub_cancel_left]
    exact kap_bound n m hn Γ hΓr B π _ _ _ _ δ θ hπ (hEf _).1 (hEf _).2.1 (fsh_bound p δ hpδ _) hG' hδ2 q d
  refine ⟨A, fun q i => le_trans (hκ q i) hθδ, ?_⟩
  intro x hx
  have hsofq : ∀ (q : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1)) (s : Fin 4), q.1.val % 2 = s.val % 2 →
      q.2.val % 2 = s.val / 2 → sof q = s := by
    intro q s h1 h2; rw [hsof]; ext; simp only; omega
  have hAq : ∀ (q : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1)) (s : Fin 4), q.1.val % 2 = s.val % 2 →
      q.2.val % 2 = s.val / 2 →
      A q = fun d => circA n m B q + kap n m Γ B π (2 + s.val * SL n m B) (Ef s).1 (Ef s).2 (fsh p s) q d := by
    intro q s h1 h2; rw [hAdef]; simp only; rw [hsofq q s h1 h2]
  have SX := fun s : Fin 4 => slot_x n m Γ B hB hn h2n h5m hΓr (fun q => hA q) hG' π δ θ hπ hθ1 hδ1 hδ2 s.val s.isLt
    (fsh p s) (fsh_bound p δ hpδ s) (Ef s).1 (Ef s).2 (hEf s).1 (hEf s).2.1 (hEf s).2.2.1 (hEf s).2.2.2 x hx
  have hNpos : 0 < 2 ^ n - 1 := by have := Nat.one_lt_two_pow (by omega : n ≠ 0); omega
  have hAb : ∀ q i, 0.4 ≤ A q i ∧ A q i ≤ 0.6 := by
    intro q i; have := abs_le.mp (hκ q i); have := hA q; norm_num at this ⊢; constructor <;> linarith
  have hΓpos : (0 : ℝ) < Γ := by
    have : (0 : ℚ) < Γ := by linarith
    exact_mod_cast this
  have hM := lemma_4_3 (2 ^ n - 1) hNpos Γ hΓpos A (circG n m B) hAb hG x hx
  set M := mesaMax (2 ^ n - 1) Γ A (circG n m B) x with hMdef
  have hle : ∀ q, mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q) (A q) (circG n m B q) x ≤ M := by
    intro q; rw [hMdef]; unfold mesaMax
    exact Finset.le_sup' (fun q => mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q) (A q)
      (circG n m B q) x) (Finset.mem_univ q)
  have hup : ∀ s : Fin 4, tv (tlBuild n m Γ B) π x (2 + s.val * SL n m B + SL n m B - 1) + fsh p s ≤ M := by
    intro s
    rcases (SX s).2.1 with h | ⟨q, hq1, hq2, hq⟩
    · linarith [hM.1]
    · rw [← hAq q s hq1 hq2] at hq; exact le_trans hq (hle q)
  have hwin : ∃ s : Fin 4, tv (tlBuild n m Γ B) π x (2 + s.val * SL n m B + SL n m B - 1) + fsh p s = M := by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun q => mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q) (A q) (circG n m B q) x)
    have hqM : mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q) (A q) (circG n m B q) x = M := by
      rw [hMdef]; unfold mesaMax; exact hq.symm
    have hN1 : (1 : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hNpos
    have hd : dInf x (gridPt (2 ^ n - 1) q) < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) := by
      by_contra hcon
      push Not at hcon
      have hΓN : 12 * ((2 ^ n - 1 : ℕ) : ℝ) ≤ Γ := by
        rw [Ncast]; have : ((12 * ((2 : ℚ) ^ n - 1) : ℚ) : ℝ) ≤ (Γ : ℝ) := by exact_mod_cast hΓ
        push_cast at this; exact this
      have hfar : 1 / ((2 ^ n - 1 : ℕ) : ℝ) / 2 + 3 / (Γ : ℝ) ≤ dInf x (gridPt (2 ^ n - 1) q) := by
        refine le_trans ?_ hcon
        have h3 : 3 / (Γ : ℝ) ≤ 3 / (12 * ((2 ^ n - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hΓN
        have e : 1 / ((2 ^ n - 1 : ℕ) : ℝ) / 2 + 3 / (12 * ((2 ^ n - 1 : ℕ) : ℝ)) =
            3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) := by field_simp; ring
        linarith
      have hgp : ∀ i, 0 ≤ gridPt (2 ^ n - 1) q i ∧ gridPt (2 ^ n - 1) q i ≤ 1 := by
        intro i
        have hNp : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by linarith
        fin_cases i
        · simp only [Fin.zero_eta]; rw [gp0]
          refine ⟨by positivity, (div_le_one hNp).mpr ?_⟩
          exact_mod_cast Nat.lt_succ_iff.mp q.1.isLt
        · simp only [Fin.mk_one]; rw [gp1]
          refine ⟨by positivity, (div_le_one hNp).mpr ?_⟩
          exact_mod_cast Nat.lt_succ_iff.mp q.2.isLt
      have hg1 : ∀ i, -1 ≤ circG n m B q i ∧ circG n m B q i ≤ 1 := by
        intro i; have := hG q i; norm_num at this; constructor <;> linarith
      have hA1 : ∀ i, 0 ≤ A q i ∧ A q i ≤ 1 := by
        intro i; have := hAb q i; norm_num at this; constructor <;> linarith
      have := lemma_4_2 (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (by positivity) hΓpos (gridPt (2 ^ n - 1) q)
        (circG n m B q) (A q) hgp hg1 hA1 x hx hfar
      linarith [hM.1]
    set s : Fin 4 := sof q with hs
    have hq1 : q.1.val % 2 = s.val % 2 := by rw [hs, hsof]; simp only; omega
    have hq2 : q.2.val % 2 = s.val / 2 := by rw [hs, hsof]; simp only; omega
    refine ⟨s, ?_⟩
    have := (SX s).2.2 q hq1 hq2 hd
    rw [← hAq q s hq1 hq2, hqM] at this
    exact this (by linarith [hM.1]) (by linarith [hM.2])
  have hO : ∀ s : Fin 4, 0 ≤ tv (tlBuild n m Γ B) π x (2 + s.val * SL n m B + SL n m B - 1) :=
    fun s => (SX s).1
  have F := fun f hf => tv_final n m Γ B hB hn hBn π x f hf
  rw [tlOutput_eq, tlBuild_length, show 4 * SL n m B + 6 + 1 = 2 + 4 * SL n m B + 5 by ring]
  refine final_max (tv (tlBuild n m Γ B) π x) (2 + 4 * SL n m B)
    (fun s => 2 + s.val * SL n m B + SL n m B - 1) p hp1 ?_ ?_ ?_ ?_ ?_ ?_ hO M hM hup hwin
  · have := F 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this]; simp [finalGate, mkG, hpdef]
  · rw [F 1 (by norm_num)]; simp [finalGate, mkG, hpdef]
  · rw [F 2 (by norm_num)]; simp [finalGate, mkG, hpdef]
  · rw [F 3 (by norm_num)]; simp [finalGate, mkG, hpdef]
  · rw [F 4 (by norm_num)]; simp [finalGate, mkG, hpdef]
  · rw [F 5 (by norm_num)]; simp [finalGate, mkG, hpdef]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 NetworkEquilibriumCLS.LinearNash.FGHS25.TLB
  NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem solution : ∃ FG Fd : List Bool → List Bool, PolyTime FG ∧ PolyTime Fd ∧
    ∀ (n m : ℕ) (Γ δ' : ℚ) (B : ConstrSOSP.Circuit) (rest : List Bool),
      1 ≤ n → B.WF → 2 * n ≤ B.n → 5 * m ≤ B.n → 12 * ((2 : ℚ) ^ n - 1) ≤ Γ → 0 < δ' →
      (∀ q, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55) →
      (∀ q i, -0.01 ≤ circG n m B q i ∧ circG n m B q i ≤ 0.01) →
      ∃ (gates : List TLGate) (δ : ℚ),
        FG (encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest) =
          encList tlGateCode gates ∧
        Fd (encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest) =
          encRat δ ∧
        TLValid gates ∧ 0 < δ ∧
        ∀ π : ℕ → ℝ, (∀ k, |π k| ≤ (δ : ℝ)) →
          ∃ A : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1) → Fin 5 → ℝ,
            (∀ q i, |A q i - circA n m B q| ≤ (δ' : ℝ)) ∧
            ∀ x : Fin 2 → ℝ, InCube x → tlOutput gates π x = mesaMax (2 ^ n - 1) Γ A (circG n m B) x := by
  obtain ⟨FG, Fd, hFG, hFd, hspec⟩ := tl_poly_wf
  refine ⟨FG, Fd, hFG, hFd, ?_⟩
  intro n m Γ δ' B rest hn hB h2n h5m hΓ hδ' hA hG
  obtain ⟨e1, e2⟩ := hspec n m Γ δ' B rest hB h2n h5m
  have hΓ0 : 0 ≤ Γ := by
    have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨tlBuild n m Γ B, tlDelta n m Γ δ', e1, e2, tlBuild_valid n m Γ B hB hn (by omega),
    (delta_facts n m Γ δ' hΓ0 hδ').1, ?_⟩
  intro π hπ
  exact robust_sem n m Γ δ' B hn hB h2n h5m hΓ hδ' hA hG π hπ
