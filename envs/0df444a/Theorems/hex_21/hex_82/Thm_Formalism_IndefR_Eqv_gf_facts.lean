-- Prove2me | Theorems.hex_21.hex_82.Thm_Formalism_IndefR_Eqv_gf_facts
-- name    : Formalism.IndefR.Eqv.gf_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:56:45.51057+00:00
-- url     : https://prove2.me/theorems/21827b8e-0c86-5585-ae9e-a82040c04fad
-- title:
--   Eqv: gf facts
-- statement:
--   The Eqv construction uses the gf facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodGA.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodGA.lean#L46-L50

import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_e2.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_UnimodP
import Definitions.hex_ac.hex_d7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJUnimod
import Definitions.hex_25.hex_12.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AdUnimod
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)

theorem Formalism.IndefR.Eqv.gf_facts : T2Space (UI.instV fr).Gf ∧ LocallyCompactSpace (UI.instV fr).Gf ∧
    SecondCountableTopology (UI.instV fr).Gf := by sorry
