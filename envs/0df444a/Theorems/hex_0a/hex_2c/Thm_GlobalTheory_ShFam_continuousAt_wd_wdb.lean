-- Prove2me | Theorems.hex_0a.hex_2c.Thm_GlobalTheory_ShFam_continuousAt_wd_wdb
-- name    : GlobalTheory.ShFam.continuousAt_wd_wdb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:46:56.1477+00:00
-- url     : https://prove2.me/theorems/0a2c57bf-22bc-5d05-bb2f-82ba8eb27f32
-- title:
--   Sh Fam: continuous At wd wdb
-- statement:
--   The Sh Fam construction uses the continuous At wd wdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerFormLocallyBounded.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerFormLocallyBounded.lean#L12-L23

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_c3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerFormLocallyBounded
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam
open ReciprocityTheory.L2DbarEstimates

theorem GlobalTheory.ShFam.continuousAt_wd_wdb {d : ℕ} {g : V d → ℂ} {v : V d} (hg : ContDiffAt ℝ 2 g v) (j k : Fin d) :
    ContinuousAt (fun w => wd d j (wdb d k g) w) v := by sorry
