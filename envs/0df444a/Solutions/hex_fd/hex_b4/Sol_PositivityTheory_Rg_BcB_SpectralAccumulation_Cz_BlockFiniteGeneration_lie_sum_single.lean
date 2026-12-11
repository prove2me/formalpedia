-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration.lie_sum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:53.644598+00:00
-- url     : https://prove2.me/submissions/0b75b10a-90a0-4084-ba40-249ba68aceb4

import Definitions.hex_b2.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksDefs
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_f9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTens
import Definitions.hex_50.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksFgA
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs GlobalTheory.SmGL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
theorem _root_.solution (X : Lie E (r + s)) (F : Sm E (r + s)) :
    lie E (r + s) X F = ∑ p, ∑ q, lie E (r + s) (toL (Matrix.single p q (X p q))) F := by
  have hdec : X = ∑ p, ∑ q, (toL (Matrix.single p q (X p q)) : Lie E (r + s)) :=
    Matrix.matrix_eq_sum_single (Matrix.of X)
  conv_lhs => rw [hdec]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, LinearMap.sum_apply]
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
