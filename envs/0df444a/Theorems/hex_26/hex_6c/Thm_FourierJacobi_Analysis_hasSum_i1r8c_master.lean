-- Prove2me | Theorems.hex_26.hex_6c.Thm_FourierJacobi_Analysis_hasSum_i1r8c_master
-- name    : FourierJacobi.Analysis.hasSum_i1r8c_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:57:13.969854+00:00
-- url     : https://prove2.me/theorems/266cc2c5-dbc6-40ff-bffb-7fe8328b7aae
-- title:
--   Analysis: has Sum i1r8c master
-- statement:
--   The Analysis construction uses the has Sum i1r8c master property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L827-L841
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L827-L841

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem FourierJacobi.Analysis.hasSum_i1r8c_master (q t d U V T : ℂ)
    (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q-1 ≠ 0)
    (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    HasSum (fun p : I1Cell 14 => masterTerm q t d U V T 1 p.val)
      (((1 - t ^ 2) ^ 3 * (T * V) / t^2) * (1 - T * V * t / d)⁻¹ * (1 - (T * V) ^ 2 * t ^ 2)⁻¹ * (q⁻¹ * (1 - q⁻¹)⁻¹)) := by sorry
