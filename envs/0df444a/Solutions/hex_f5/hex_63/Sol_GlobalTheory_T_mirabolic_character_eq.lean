-- Prove2me | solution 1 for GlobalTheory.T.mirabolic_character_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:35:54.212516+00:00
-- url     : https://prove2.me/submissions/b24d61f7-414f-4148-b3d8-56135a8ca5e8

import Mathlib
import Definitions.hex_21.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEq
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_22.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEqStatement
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_CompanionTheory_BZMir_mirChar_eq_thetaA_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Fun.MirCharEq k := by
  first | exact @GlobalTheory.CompanionTheory.BZMir.mirChar_eq_thetaA_single | exact GlobalTheory.CompanionTheory.BZMir.mirChar_eq_thetaA_single | (intros; apply GlobalTheory.CompanionTheory.BZMir.mirChar_eq_thetaA_single <;> assumption)
end _root_.GlobalTheory.T
