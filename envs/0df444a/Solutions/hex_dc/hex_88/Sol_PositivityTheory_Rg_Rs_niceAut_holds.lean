-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.niceAut_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:58.491836+00:00
-- url     : https://prove2.me/submissions/c7000a31-46d8-4260-885f-b226ffb17158

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Definitions.hex_46.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_AutomorphicLipschitz_NiceAut
import Theorems.hex_77.hex_a2.Thm_PositivityTheory_Rg_Rs_JNiceAut_lip_of_autForm
import Theorems.hex_30.hex_ad.Thm_GlobalTheory_CompanionTheory_AutLevel_exists_open_level
import Theorems.hex_fc.hex_e9.Thm_GlobalTheory_CompanionTheory_LeftInv_isLeftInvariant_of_isAutForm
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Set
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : NiceAut := by
  intro E _ _ _ N φ hφ hcen
  exact { cont := ContAut.continuous_of_isOpen_stab E N φ hφ.level
          left := GlobalTheory.CompanionTheory.LeftInv.isLeftInvariant_of_isAutForm E N φ hφ
          centre := hcen
          level := GlobalTheory.CompanionTheory.AutLevel.exists_open_level E N φ hφ
          lip := fun R => JNiceAut.lip_of_autForm φ hφ R }
end PositivityTheory.Rg.Rs
