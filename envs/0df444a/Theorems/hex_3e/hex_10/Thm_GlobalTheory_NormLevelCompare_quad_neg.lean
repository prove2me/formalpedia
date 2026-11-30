-- Prove2me | Theorems.hex_3e.hex_10.Thm_GlobalTheory_NormLevelCompare_quad_neg
-- name    : GlobalTheory.NormLevelCompare.quad_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:08.003587+00:00
-- url     : https://prove2.me/theorems/3e10b88d-966e-5239-b084-191d91907302
-- title:
--   Norm Level Compare: quad neg
-- statement:
--   The Norm Level Compare construction uses the quad neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L453-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L453-L455

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}

theorem GlobalTheory.NormLevelCompare.quad_neg (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d (-δ) := by sorry
