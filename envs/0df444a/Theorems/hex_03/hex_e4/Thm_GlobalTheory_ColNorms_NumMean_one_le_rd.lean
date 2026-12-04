-- Prove2me | Theorems.hex_03.hex_e4.Thm_GlobalTheory_ColNorms_NumMean_one_le_rd
-- name    : GlobalTheory.ColNorms.NumMean.one_le_rd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:46.089162+00:00
-- url     : https://prove2.me/theorems/03e4c6ac-1fa8-5db4-b7b1-ecb93da480f6
-- title:
--   Num Mean: one le rd
-- statement:
--   The Num Mean construction uses the one le rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorUnitExponentialEstimate.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ErrorUnitExponentialEstimate.lean#L21-L27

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

theorem GlobalTheory.ColNorms.NumMean.one_le_rd (N : NumDatum) : 1 ≤ N.rd := by sorry
