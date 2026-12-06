-- Prove2me | Theorems.hex_13.hex_65.Thm_GlobalTheory_GLSlice_growth_slice
-- name    : GlobalTheory.GLSlice.growth_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:53.030227+00:00
-- url     : https://prove2.me/theorems/1365141a-35ee-5052-8d8d-80cdb1019a9f
-- title:
--   GLSlice: growth slice
-- statement:
--   The GLSlice construction uses the growth slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L301-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L301-L312

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ} (f : Fin b ↪ Fin a)

theorem GlobalTheory.GLSlice.growth_slice (g : GA E a) (ψ : Sm E a)
    (h : ∀ g, ∃ (C : ℝ) (N : ℕ), ∀ y, ‖ψ.1 (g * infGL E a y)‖ ≤ C * height y ^ N) :
    ∀ m, ∃ (C : ℝ) (N : ℕ), ∀ y, ‖(slice f g ψ).1 (m * infGL E b y)‖ ≤ C * height y ^ N := by sorry
