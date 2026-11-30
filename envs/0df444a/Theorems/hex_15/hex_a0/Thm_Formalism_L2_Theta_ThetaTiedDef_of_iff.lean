-- Prove2me | Theorems.hex_15.hex_a0.Thm_Formalism_L2_Theta_ThetaTiedDef_of_iff
-- name    : Formalism.L2.Theta.ThetaTiedDef.of_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:46:09.884426+00:00
-- url     : https://prove2.me/theorems/15a030ef-1298-533c-9ae1-5040461f8851
-- title:
--   Theta Tied Def: of iff
-- statement:
--   The Theta Tied Def construction uses the of iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedDef.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedDef.lean#L44-L57

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : ThetaX D}

theorem Formalism.L2.Theta.ThetaTiedDef.of_iff {T : ThetaTied D X} (sm : ThetaSmoothnessCondition T) (ty : TypTied T) (h1 : AutFunDefIffSm D)
    (h2 : IsoDefIffTypeAt T) : ThetaTiedDef T := by sorry
