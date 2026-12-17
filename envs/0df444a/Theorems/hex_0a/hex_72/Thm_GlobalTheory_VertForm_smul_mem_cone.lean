-- Prove2me | Theorems.hex_0a.hex_72.Thm_GlobalTheory_VertForm_smul_mem_cone
-- name    : GlobalTheory.VertForm.smul_mem_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:41:56.08378+00:00
-- url     : https://prove2.me/theorems/0a72b829-d84a-593a-bded-fe13eadcca7f
-- title:
--   Vert Form: smul mem cone
-- statement:
--   The Vert Form construction uses the smul mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemConeOfMem.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemConeOfMem.lean#L58-L60

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.Mean4O
open scoped NNReal
open GlobalTheory GlobalTheory.VertForm
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {D : ℕ}
variable {num : Form E D} {G : Set E}

theorem GlobalTheory.VertForm.smul_mem_cone {x : E} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ cone num G) : c • x ∈ cone num G := by sorry
