-- Prove2me | Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
-- name    : Formalism.L2.SG.LocWSOf.goodW_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:18:30.337446+00:00
-- url     : https://prove2.me/theorems/240cb90a-c2b7-5bfb-922c-b4f7efc43b48
-- title:
--   Loc WSOf: good W of
-- statement:
--   The Loc WSOf construction uses the good W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LocWSOf.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LocWSOf.lean#L138-L145

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.LocWSOf.goodW_of (C : Choice X θ) (u u' : D.what₂.Word) (τ : D.what₂.Tau)
    (hc : ColsTypeTr C u τ) (hc' : ColsTypeTr C u' τ) (hz : ZTr C u τ) (hz' : ZTr C u' τ) (hh : HaarTr C τ) :
    GoodW D τ u u' θ (locW C u u' τ) := by sorry
