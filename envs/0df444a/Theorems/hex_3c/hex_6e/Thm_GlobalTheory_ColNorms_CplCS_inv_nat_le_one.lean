-- Prove2me | Theorems.hex_3c.hex_6e.Thm_GlobalTheory_ColNorms_CplCS_inv_nat_le_one
-- name    : GlobalTheory.ColNorms.CplCS.inv_nat_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:20:13.53439+00:00
-- url     : https://prove2.me/theorems/3c6ee3be-c6c5-5ba3-8b3f-f29f229a8996
-- title:
--   Cpl CS: inv nat le one
-- statement:
--   The Cpl CS construction uses the inv nat le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoupledClassSumCauchySchwarz.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoupledClassSumCauchySchwarz.lean#L54-L54

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoupledClassSumCauchySchwarz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.CplCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.ColNorms.CplCS.inv_nat_le_one (n : ℕ) : ((n : ℝ))⁻¹ ≤ 1 := by sorry
