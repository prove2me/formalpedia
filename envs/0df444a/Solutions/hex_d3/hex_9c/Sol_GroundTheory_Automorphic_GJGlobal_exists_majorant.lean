-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:02:05.589427+00:00
-- url     : https://prove2.me/submissions/1ce56c48-4849-43b7-8051-e30a01cac458

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_da.hex_08.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_nonneg
import Theorems.hex_79.hex_2f.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_le_norm_infPartPi
import Theorems.hex_66.hex_8e.Thm_GroundTheory_Automorphic_GJGlobal_exists_majorant_pi
import Theorems.hex_5b.hex_d2.Thm_GroundTheory_Automorphic_GJMatrix_mem_matrixSchwartzBruhat
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ X : Matrix (Fin n) (Fin n) 𝔸[K],
      ‖Φ X‖ ≤ C * ((1 + infNorm X) ^ M)⁻¹ * (if IsInBox I X then 1 else 0) := by
  obtain ⟨C, hC, L, hL, h⟩ := exists_majorant_pi (mem_matrixSchwartzBruhat.mp hΦ) M
  set L' : Set 𝔸ᶠ[K] := ⋃ p : Fin n × Fin n, (fun q => q p) '' L with hL'
  have hL'c : IsCompact L' := isCompact_iUnion fun p => hL.image (continuous_apply p)
  obtain ⟨I, hI⟩ := exists_subset_idealFiniteAdeles hL'c
  set c : ℝ := max 1 (n * n * Fintype.card (InfinitePlace K) : ℝ) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  refine ⟨C * c ^ M, mul_nonneg hC (pow_nonneg (zero_le_one.trans hc1) _), I, fun X => ?_⟩
  have hX : Φ X = (fun z => Φ (Matrix.of fun i j => z (i, j))) (matrixCoordEquiv X) := rfl
  rw [hX]
  refine (h _).trans ?_
  set a := ‖infPartPi (matrixCoordEquiv X)‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ infNorm X := infNorm_nonneg X
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have h1 : 1 + infNorm X ≤ c * (1 + a) := by
    have := infNorm_le_norm_infPartPi X
    have h2 : (n * n * Fintype.card (InfinitePlace K) : ℝ) ≤ c := le_max_right _ _
    nlinarith
  have hinf : ((1 + a) ^ M)⁻¹ ≤ c ^ M * ((1 + infNorm X) ^ M)⁻¹ :=
    calc ((1 + a) ^ M)⁻¹ = c ^ M * ((c * (1 + a)) ^ M)⁻¹ := by
          rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc0.ne'), one_mul]
      _ ≤ c ^ M * ((1 + infNorm X) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
            h1 M)) (by positivity)
  have hind : L.indicator (fun _ => (1 : ℝ)) (finPartPi (matrixCoordEquiv X)) ≤
      (if IsInBox I X then 1 else 0) := by
    by_cases hmem : finPartPi (matrixCoordEquiv X) ∈ L
    · have hbox : IsInBox I X := fun i j => hI (mem_iUnion.2 ⟨(i, j), _, hmem, rfl⟩)
      rw [indicator_of_mem hmem, if_pos hbox]
    · rw [indicator_of_notMem hmem]
      split_ifs <;> norm_num
  calc C * ((1 + a) ^ M)⁻¹ * L.indicator (fun _ => (1 : ℝ)) (finPartPi (matrixCoordEquiv X))
      ≤ C * (c ^ M * ((1 + infNorm X) ^ M)⁻¹) * (if IsInBox I X then 1 else 0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinf hC) hind
          (indicator_nonneg (fun _ _ => zero_le_one) _) (mul_nonneg hC (by positivity))
    _ = C * c ^ M * ((1 + infNorm X) ^ M)⁻¹ * (if IsInBox I X then 1 else 0) := by ring
end GroundTheory.Automorphic.GJGlobal
