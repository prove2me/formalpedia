-- Prove2me | Theorems.hex_2c.hex_6a.Thm_Formalism_MainNotions_DIV_deg_core
-- name    : Formalism.MainNotions.DIV.deg_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:34:51.402551+00:00
-- url     : https://prove2.me/theorems/2c6a3406-6115-5fff-a9dc-47e6a1db0f6f
-- title:
--   DIV: deg core
-- statement:
--   The DIV construction uses the deg core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L120-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L120-L132

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.BasicNotions.DV
variable {D : D7}

theorem Formalism.MainNotions.DIV.deg_core {A B W f S0 S1 kN kT T b1 P Q : ℝ} (hA : |A| ≤ W + f * (P * S1) + T * (P * b1))
    (hB : |B| ≤ Q * f * (S0 + (kN + kT))) (hW : 0 ≤ W) (hf : 0 ≤ f) (hS0 : 0 ≤ S0) (hS : S0 ≤ S1) (hkN : 0 ≤ kN)
    (hkT : kT ≤ kN) (hT : 0 ≤ T) (hb : 0 ≤ b1) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    |A - B| ≤ 2 * W + (P + 2 * Q) * (f * (S1 + kN) + T * b1) := by sorry
