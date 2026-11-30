-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilUnimod.nilUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:06.429211+00:00
-- url     : https://prove2.me/submissions/9e738e54-991c-4ae4-a033-4b6aad780f5b

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
import Theorems.hex_64.hex_8f.Thm_GlobalTheory_CompanionTheory_NilUnimod_rightInvariant
import Theorems.hex_41.hex_4e.Thm_GlobalTheory_CompanionTheory_NilUnimod_isClosed_nilSet
import Theorems.hex_ec.hex_21.Thm_GlobalTheory_CompanionTheory_NilUnimod_contract
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_QuotDiscrete_isInvInvariant_of_isMulRightInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NilUnimod
theorem _root_.solution : PositivityTheory.RgBcC.NilUni := by
  intro n _ _ W₁ W₂ h12 N hN
  have hcl : IsClosed (N : Set (G n)) := hN ▸ isClosed_nilSet W₁ W₂
  refine ⟨hcl, fun ν _ => ?_⟩
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  haveI : LocallyCompactSpace (GL (Fin n) ℂ) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology (GL (Fin n) ℂ) := Units.isEmbedding_embedProduct.secondCountableTopology
  haveI : LocallyCompactSpace N := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : ν.IsMulRightInvariant := rightInvariant (fun u C hC => contract h12 N hN u C hC) ν
  exact GlobalTheory.QuotDiscrete.isInvInvariant_of_isMulRightInvariant ν
end GlobalTheory.CompanionTheory.NilUnimod
