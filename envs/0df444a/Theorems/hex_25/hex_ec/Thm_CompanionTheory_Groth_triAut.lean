-- Prove2me | Theorems.hex_25.hex_ec.Thm_CompanionTheory_Groth_triAut
-- name    : CompanionTheory.Groth.triAut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:39.077197+00:00
-- url     : https://prove2.me/theorems/25ec3b68-c444-55e7-bd13-aa314fc3e8bd
-- title:
--   Groth: tri Aut
-- statement:
--   The Groth construction uses the tri Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/TriSupportedLe.lean#L176-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/TriSupportedLe.lean#L176-L176

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open CompanionTheory CompanionTheory.Groth

theorem CompanionTheory.Groth.triAut : TriAut := by sorry
