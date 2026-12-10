-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Untw.untwOfReal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T10:48:53.682468+00:00
-- url     : https://prove2.me/submissions/a8d07269-f129-4870-841e-f8b5427aa483

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_dd.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSum
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
import Definitions.hex_b1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
import Definitions.hex_8b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasInfCharGL
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_b2.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_UntwistedCharacters_HasInfCharGLTopZero
import Theorems.hex_ab.hex_4f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_hasInfCharGL_space
import Theorems.hex_c3.hex_1c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_exists_infOf
import Theorems.hex_de.hex_ff.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_untw_of_infOf
import Theorems.hex_0c.hex_3d.Thm_GlobalTheory_BcSpehProof_hasInfCharGL_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
theorem _root_.solution : UntwOfReal := by
  intro E _ _ _ N t n ht hne hn hrs
  choose mf hmf using exists_infOf t ht
  have heq : ∀ τ, n τ = mf τ := fun τ =>
    GlobalTheory.BcSpehProof.hasInfCharGL_unique hne (hn τ) (hasInfCharGL_space t τ (mf τ) (hmf τ))
  exact untw_of_infOf t ht mf hmf fun τ x hx => (hrs τ).1 x (heq τ ▸ hx)
end PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
