-- Prove2me | Theorems.hex_28.hex_a5.Thm_ReciprocityTheory_PGsh_fischer_sum_right
-- name    : ReciprocityTheory.PGsh.fischer_sum_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:20:03.813836+00:00
-- url     : https://prove2.me/theorems/28a5bd7d-a876-4638-ac79-6dcd7da44f67
-- title:
--   PGsh: fischer sum right
-- statement:
--   The PGsh construction uses the fischer sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FischerSmulRight.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FischerSmulRight.lean#L118-L126

import Definitions.hex_d6.hex_8f.Def_ReciprocityTheory_DualLattices_FischerAdjointStatement
import Definitions.hex_e0.hex_04.Def_ReciprocityTheory_DualLattices_FischerSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Classical
open ReciprocityTheory ReciprocityTheory.PGsh
variable {ν : ℕ} {ι : Type*}

theorem ReciprocityTheory.PGsh.fischer_sum_right {α : Type*} (s : Finset α) (P : MvPolynomial (Fin ν × ι) ℂ)
    (f : α → MvPolynomial (Fin ν × ι) ℂ) :
    fischer P (∑ i ∈ s, f i) = ∑ i ∈ s, fischer P (f i) := by sorry
