-- Prove2me | Theorems.hex_0e.hex_36.Thm_GlobalTheory_Mean4O_fR_sub_eq_top_sub
-- name    : GlobalTheory.Mean4O.fR_sub_eq_top_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:28:54.917518+00:00
-- url     : https://prove2.me/theorems/0e36eba2-54bf-5684-9738-d1656e42495b
-- title:
--   Mean4 O: f R sub eq top sub
-- statement:
--   The Mean4 O construction uses the f R sub eq top sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FRSubEqTopSub.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FRSubEqTopSub.lean#L60-L74

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.fR_sub_eq_top_sub : ∀ (D : D7) (Y : DV.ShimX D.what₂.Tau) (T : Real0 Y) (B B' : ℝ) (c : Y.Comp) (u : GlobalTheory.Mean4.Wt Y) (s R : ℝ), (T.M c).Smooth ((T.F c).phR R u) → T.fR B c u s R - T.fR B' c u s R = (T.K B c).top (T.L B c u + s • T.a B c) - (T.K B' c).top (T.L B' c u + s • T.a B' c) := by sorry
