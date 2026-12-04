-- Prove2me | Theorems.hex_26.hex_01.Thm_P2M_Formalism_IndefR_Fin_symplO_left_e__3a17546f342b
-- name    : P2M_Formalism_IndefR_Fin_symplO_left_e__3a17546f342b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:27:33.760123+00:00
-- url     : https://prove2.me/theorems/2601cade-09c3-5dcf-93df-d856efa8002a
-- title:
--   P2 M Formalism Indef R Fin sympl O left e  3a17546f342b: P2 M Formalism Indef R Fin sympl O left e  3a17546f342b
-- statement:
--   The P2 M Formalism Indef R Fin sympl O left e  3a17546f342b construction uses the P2 M Formalism Indef R Fin sympl O left e  3a17546f342b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AffineProjectionSplitting.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/AffineProjectionSplitting.lean#L24-L37

import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AffineProjectionSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)

theorem P2M_Formalism_IndefR_Fin_symplO_left_e__3a17546f342b {e₁ : AE D} {t y : WO S T} (hy : IsHalf (cA D e₁) y) :
    symplO S T t y = symplO S T (t.map (fun a => e₁ * a)) y := by sorry

alias «Formalism».«IndefR».«Fin».«symplO_left_e₁» := P2M_Formalism_IndefR_Fin_symplO_left_e__3a17546f342b
