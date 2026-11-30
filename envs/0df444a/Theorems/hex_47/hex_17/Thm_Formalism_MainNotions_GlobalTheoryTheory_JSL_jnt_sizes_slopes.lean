-- Prove2me | Theorems.hex_47.hex_17.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_jnt_sizes_slopes
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_sizes_slopes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:01:51.698045+00:00
-- url     : https://prove2.me/theorems/47176d66-053d-5451-8d37-8f9b5ce46bf2
-- title:
--   JSL: jnt sizes slopes
-- statement:
--   The JSL construction uses the jnt sizes slopes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1607-L1691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1607-L1691

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_sizes_slopes (D : D7) (L : SizeData₂ D) (hS : SizesAt L) (hx2 : 2 ≤ L.sc.x)
    (hX : L.sc.x ^ 14 ≤ L.sc.X') :
    Real.log (D.R.k : ℝ) ≤ 5 * Real.log L.sc.x ∧
    (D.R.f : ℝ) * D.R.k * (L.sc.b' + L.Sc) ≤ D.host.TT.card * L.sc.a ∧
    (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 ≤ D.host.TT.card * L.sc.a := by sorry
