-- Prove2me | Theorems.hex_04.hex_88.Thm_GlobalTheory_ColNorms_NumMean_N_le
-- name    : GlobalTheory.ColNorms.NumMean.N_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:14.19506+00:00
-- url     : https://prove2.me/theorems/04884d91-1790-53b7-98fb-24e4d2e905a8
-- title:
--   Num Mean: N le
-- statement:
--   The Num Mean construction uses the N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorUnitExponentialEstimate.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorUnitExponentialEstimate.lean#L40-L44

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_1a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorUnitExponentialEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.NumMean
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms

theorem GlobalTheory.ColNorms.NumMean.N_le (N : NumDatum) {j : ℕ} (hj : j ≤ N.R.m) : (N.R.N j : ℝ) ≤ N.Nm := by sorry
