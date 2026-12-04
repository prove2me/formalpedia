-- Prove2me | solution 1 for GlobalTheory.BranchNorm.pairK_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:36:20.609657+00:00
-- url     : https://prove2.me/submissions/9f0a6d43-306e-4d20-be16-965aff3592d6

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_ad.hex_07.Thm_Formalism_L2_DIV_pairSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.BranchNorm
open GlobalTheory.BrCompare GlobalTheory.BranchFormula GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι]
namespace GlobalTheory.BranchNorm
theorem _root_.solution (s : K →+* ℂ) (hs : ∀ x, s (star x) = star (s x)) {m : ℕ} (w : ι → DomWeight m)
    {G : ι → Matrix (Fin m) (Fin m) K} (hG : ∀ τ, ((G τ).map s).PosDef) (x y : VV K w) :
    star (pairK w G x y) = pairK w G y x :=
  (pairSymm K ι m w G fun τ => by
    ext a b
    apply s.injective
    rw [Matrix.conjTranspose_apply, hs]
    exact (hG τ).isHermitian.apply a b).eq x y
end GlobalTheory.BranchNorm
