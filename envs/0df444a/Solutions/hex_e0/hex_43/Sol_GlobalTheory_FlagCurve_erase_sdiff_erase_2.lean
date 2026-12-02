-- Prove2me | solution 2 for GlobalTheory.FlagCurve.erase_sdiff_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:33.055532+00:00
-- url     : https://prove2.me/submissions/9dc0c7a8-7ba3-4f0a-8545-97505615dfd5

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
namespace GlobalTheory.FlagCurve
theorem _root_.solution {σ : Type} [DecidableEq σ] {W Cr : Finset σ} (hd : Disjoint W Cr) {p q : σ}
    (hp : p ∈ W) (hq : q ∈ Cr) : (W ∪ Cr).erase p \ Cr.erase q = insert q (W.erase p) := by
  have hpC : p ∉ Cr := Finset.disjoint_left.mp hd hp
  have hqW : q ∉ W := fun h => Finset.disjoint_left.mp hd h hq
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
  by_cases hxq : x = q
  · subst hxq; simp [hqW, hq]; rintro rfl; exact hpC hq
  · by_cases hxW : x ∈ W
    · have : x ∉ Cr := Finset.disjoint_left.mp hd hxW
      simp [hxq, hxW, this]
    · simp [hxq, hxW]
end GlobalTheory.FlagCurve
