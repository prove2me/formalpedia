-- Prove2me | solution 1 for GlobalTheory.SquareDict.AlgSmall.pr_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:20:38.735037+00:00
-- url     : https://prove2.me/submissions/8204dda5-8f79-4df9-8c78-9af3cf38c305

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_SquareDict_AlgSmall_prL_onb
import Theorems.hex_27.hex_af.Thm_GlobalTheory_SquareDict_AlgSmall_prR_onb
import Theorems.hex_3e.hex_5d.Thm_GlobalTheory_SquareDict_AlgSmall_pr_single
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict GlobalTheory.SquareDict.AlgSmall
open GlobalTheory.FockAdjoint GlobalTheory.PairLift
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S V : HSp D}
variable {U U' : HSp D} (B : Fr U) (B' : Fr U') (τ : D.what₂.Tau)
namespace GlobalTheory.SquareDict.AlgSmall
theorem _root_.solution {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (∀ i : Fin U.rank, prL U.rank U'.rank * unitMap C ((GlobalTheory.SquareComm.frSum B B').onb τ) (Fin.castAdd _ i) j =
        unitMap C (B.onb τ) i j ∧
      prR U.rank U'.rank * unitMap C ((GlobalTheory.SquareComm.frSum B B').onb τ) (Fin.castAdd _ i) j = 0) ∧
    (∀ i : Fin U'.rank, prL U.rank U'.rank * unitMap C ((GlobalTheory.SquareComm.frSum B B').onb τ) (Fin.natAdd _ i) j = 0 ∧
      prR U.rank U'.rank * unitMap C ((GlobalTheory.SquareComm.frSum B B').onb τ) (Fin.natAdd _ i) j =
        unitMap C (B'.onb τ) i j) := by
  have h := pr_single (a := U.rank) (b := U'.rank) j
  unfold unitMap
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, prL_onb, Matrix.mul_assoc (B.onb τ), (h.1 i).1]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, prR_onb, Matrix.mul_assoc (B'.onb τ), (h.1 i).2, Matrix.mul_zero,
      Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, prL_onb, Matrix.mul_assoc (B.onb τ), (h.2 i).1, Matrix.mul_zero,
      Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, prR_onb, Matrix.mul_assoc (B'.onb τ), (h.2 i).2]
end GlobalTheory.SquareDict.AlgSmall
