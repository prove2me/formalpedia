-- Prove2me | solution 1 for GlobalTheory.KZ.GaussDom.redA_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:15.018989+00:00
-- url     : https://prove2.me/submissions/9a4a5287-3ac7-4a54-bbc9-699313061c5d

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
import Theorems.hex_0f.hex_ef.Thm_GlobalTheory_KZ_GaussDom_redA_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {K : Type} [Field K] [Algebra Ω K]
  (e : K →ₐ[Ω] HahnSeries ℚ Ω)
namespace GlobalTheory.KZ.GaussDom
theorem _root_.solution (v : V) :
    redA V e ⟨algebraMap Ω K v, const_mem V e v v.2⟩ =
      algebraMap (IsLocalRing.ResidueField V) (HahnSeries ℚ (IsLocalRing.ResidueField V))
        (IsLocalRing.residue V v) := by
  apply HahnSeries.ext
  funext r
  rw [redA_coeff, algS, HahnSeries.coeff_single]
  by_cases hr : r = 0
  · rw [if_pos hr]
    congr 1
    apply Subtype.ext
    show (e (algebraMap Ω K v)).coeff r = v
    rw [coeff_const, if_pos hr]
  · rw [if_neg hr]
    have h0 : (⟨(e (algebraMap Ω K v)).coeff r, (mem_intA V e _).1 (const_mem V e v v.2) r⟩ : V) = 0 := by
      apply Subtype.ext
      show (e (algebraMap Ω K v)).coeff r = 0
      rw [coeff_const, if_neg hr]
    rw [h0, map_zero]
end GlobalTheory.KZ.GaussDom
