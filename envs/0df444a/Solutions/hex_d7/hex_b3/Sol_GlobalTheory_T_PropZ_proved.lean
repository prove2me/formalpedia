-- Prove2me | solution 1 for GlobalTheory.T.PropZ_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:38.95471+00:00
-- url     : https://prove2.me/submissions/acbc6548-4449-4ba2-be75-3d4c5952de3b

import Mathlib
import Definitions.hex_70.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProved
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_f1.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropZProvedStatement
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PropZ_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.Flat.PropZ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.PropZ_holds | exact GlobalTheory.CompanionTheory.Ar.Flat.PropZ_holds | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.PropZ_holds <;> assumption)
end _root_.GlobalTheory.T
