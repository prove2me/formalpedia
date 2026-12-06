-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix.antiJ_eq_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:49.717795+00:00
-- url     : https://prove2.me/submissions/e7a365e0-aae3-48f7-862f-71c888459ee6

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_a0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplit
import Definitions.hex_6d.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_AntiJMulSelf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
variable {R : Type} [CommRing R]
namespace PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
theorem _root_.solution {L : Type} [Field L] {n : ℕ} (i j : Fin n) :
    antiJ L n i j = if i = Fin.rev j then 1 else 0 := by
  have key : ((i : ℕ) + j + 1 = n) ↔ i = Fin.rev j := by
    have hi := i.isLt
    have hj := j.isLt
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  show (if (i : ℕ) + j + 1 = n then (1 : L) else 0) = _
  exact if_congr key rfl rfl
end PositivityTheory.Rg.BcB.F.Inert.WittBasisGramMatrix
