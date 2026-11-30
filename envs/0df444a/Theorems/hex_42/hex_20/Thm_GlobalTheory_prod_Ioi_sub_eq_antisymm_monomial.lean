-- Prove2me | Theorems.hex_42.hex_20.Thm_GlobalTheory_prod_Ioi_sub_eq_antisymm_monomial
-- name    : GlobalTheory.prod_Ioi_sub_eq_antisymm_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:28.560399+00:00
-- url     : https://prove2.me/theorems/4220ae00-f7d6-4c29-bc88-51e589f9f617
-- title:
--   Global Theory: prod Ioi sub eq antisymm monomial
-- statement:
--   The Global Theory construction uses the prod Ioi sub eq antisymm monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIoiSubEqAntisymmMonomial.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIoiSubEqAntisymmMonomial.lean#L32-L39

import Mathlib
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory.VandermondeAntisym

theorem GlobalTheory.prod_Ioi_sub_eq_antisymm_monomial : ∀ n : ℕ, (∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X i' - MvPolynomial.X i) : MvPolynomial (Fin n) ℝ) = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) • rename σ (∏ i : Fin n, (-MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (i : ℕ))) := by sorry
