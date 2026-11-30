-- Prove2me | solution 1 for PositivityTheory.KB.TwSMInt2.dual_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:54:19.37113+00:00
-- url     : https://prove2.me/submissions/a780694e-9e48-49c4-b48a-df20fc686149

import Definitions.hex_92.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_PrimalPlace
import Definitions.hex_a5.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_PrimalY
import Theorems.hex_5f.hex_b1.Thm_PositivityTheory_KB_MomentRationality_Ht_dual_place
import Theorems.hex_0f.hex_be.Thm_PositivityTheory_KB_MomentRationality_Ht_gT_ne
import Theorems.hex_97.hex_42.Thm_PositivityTheory_KB_MomentRationality_Ht_int_d
import Theorems.hex_a8.hex_f8.Thm_PositivityTheory_KB_MomentRationality_Ht_q_dual
import Theorems.hex_d9.hex_8e.Thm_PositivityTheory_KB_MomentRationality_Ht_sum_sq_ge
import Theorems.hex_ce.hex_f6.Thm_PositivityTheory_KB_MomentRationality_Ht_z_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwSMInt2
open MomentRationality MomentRationality.Ht
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.TwSMInt2
theorem _root_.solution (hL : IsTotallyComplex L) (hN : 1 ≤ N) {g : GL (Fin N) L} {z : InfinitePlace L → ℂ} {c : Sp L N}
    (hc : ∀ w, MomentRationality.mt c w = z w • (g : Matrix (Fin N) (Fin N) L).map w.embedding) {d : ℤ} (hd : d ≠ 0)
    (hdg : ∀ i j, IsIntegral ℤ ((d : L) * ((g : Matrix (Fin N) (Fin N) L)ᵀ) i j))
    {M : ℝ} {p : Sp L N} (hp : p ∈ Om L N M) {s : Fin N → ℝ} (hs : ∑ i, s i = 0) {k : Sp L N} (hk : k ∈ KS L N)
    {imin : Fin N} (himin : ∀ i, s imin ≤ s i) (y : Lat L N) (hy : y ≠ 0) :
    (M⁻¹) ^ 2 * (∑ w : InfinitePlace L, ‖z w‖⁻¹ ^ 2 + 1)⁻¹ * ((d : ℝ) ^ 2)⁻¹ * Real.exp (s imin) ^ 2 ≤
      q (dualH (actL (ofS L N (c * (p * dg L N s hs * k))) (one L N).1)) y := by
  classical
  rw [q_dual]
  set v := (g : Matrix (Fin N) (Fin N) L)ᵀ *ᵥ toL y with hv
  have hv0 : v ≠ 0 := gT_ne g hy
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra hcon
    apply hv0
    funext i
    by_contra hi
    exact hcon ⟨i, by simpa using hi⟩
  have hi1mem : v ((Finset.univ.filter fun i => v i ≠ 0).min' hne) ≠ 0 := by
    have := Finset.min'_mem _ hne
    simpa using this
  set i1 := (Finset.univ.filter fun i => v i ≠ 0).min' hne with hi1
  have hzero : ∀ j, j < i1 → v j = 0 := by
    intro j hj
    by_contra hjne
    have : i1 ≤ j := Finset.min'_le _ j (by simpa using hjne)
    exact absurd hj (not_lt.mpr this)
  have hplace := fun w => dual_place hc hp hs hk y hzero w
  set Z := ∑ w : InfinitePlace L, ‖z w‖⁻¹ ^ 2 + 1 with hZdef
  have hZ : 0 < Z := by positivity
  have hsum := sum_sq_ge hL hd hi1mem (int_d hdg y i1)
  have he : Real.exp (s imin) ≤ Real.exp (s i1) := Real.exp_le_exp.mpr (himin i1)
  have hterm : ∀ w, (M⁻¹) ^ 2 * Z⁻¹ * Real.exp (s imin) ^ 2 * ‖w.embedding (v i1)‖ ^ 2 ≤
      ∑ i, ‖((MomentRationality.mt (c * (p * dg L N s hs * k)) w)ᵀ *ᵥ toR y w) i‖ ^ 2 := by
    intro w
    refine le_trans ?_ (hplace w)
    have hzpos : 0 < ‖z w‖ := norm_pos_iff.mpr (z_ne hN hc w)
    have hzle : ‖z w‖⁻¹ ^ 2 ≤ Z := by
      have := Finset.single_le_sum (f := fun w => ‖z w‖⁻¹ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ w)
      linarith
    have hZinv : Z⁻¹ ≤ ‖z w‖ ^ 2 := by
      have := inv_anti₀ (by positivity) hzle
      rwa [inv_pow, inv_inv] at this
    calc (M⁻¹) ^ 2 * Z⁻¹ * Real.exp (s imin) ^ 2 * ‖w.embedding (v i1)‖ ^ 2
        ≤ (M⁻¹) ^ 2 * ‖z w‖ ^ 2 * Real.exp (s i1) ^ 2 * ‖w.embedding (v i1)‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  have hA : 0 ≤ (M⁻¹) ^ 2 * Z⁻¹ * Real.exp (s imin) ^ 2 := by positivity
  calc (M⁻¹) ^ 2 * Z⁻¹ * ((d : ℝ) ^ 2)⁻¹ * Real.exp (s imin) ^ 2
      = (M⁻¹) ^ 2 * Z⁻¹ * Real.exp (s imin) ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ (M⁻¹) ^ 2 * Z⁻¹ * Real.exp (s imin) ^ 2 * ∑ w : InfinitePlace L, ‖w.embedding (v i1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hA
    _ = ∑ w, (M⁻¹) ^ 2 * Z⁻¹ * Real.exp (s imin) ^ 2 * ‖w.embedding (v i1)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun w _ => hterm w
end PositivityTheory.KB.TwSMInt2
