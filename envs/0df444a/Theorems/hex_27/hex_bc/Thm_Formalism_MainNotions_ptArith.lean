-- Prove2me | Theorems.hex_27.hex_bc.Thm_Formalism_MainNotions_ptArith
-- name    : Formalism.MainNotions.ptArith
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:52.371884+00:00
-- url     : https://prove2.me/theorems/27bcc186-fa58-5977-9534-c5ef7b808db1
-- title:
--   Main Notions: pt Arith
-- statement:
--   The Main Notions construction uses the pt Arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L453-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L453-L481

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal

theorem Formalism.MainNotions.ptArith {b m Ca Cf Cb Cβ C x : ℝ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hCa : 0 ≤ Ca) (hCf : 0 ≤ Cf) (_hCb : 0 ≤ Cb)
    (hβ : 0 ≤ Cβ) (hC1 : Ca + Cβ * (Cf + Cb + Cf * Cb) ≤ C) (hC2 : Cb ≤ C) (hx : 1 ≤ x) :
    b ^ (Ca * m ^ 2) * ((b ^ Cβ) ^ (Cf * m ^ 2) * ((b ^ Cβ) ^ (Cb * m ^ 4) *
      ((b ^ Cβ) ^ (Cf * m ^ 2) * x) ^ (Cb * m ^ 2))) ≤ b ^ (C * m ^ 4) * x ^ (C * m ^ 2) := by sorry
