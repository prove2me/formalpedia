-- Prove2me | Theorems.hex_2a.hex_12.Thm_ReciprocityTheory_AnForm_R_prod_X_chartUpd
-- name    : ReciprocityTheory.AnForm.R.prod_X_chartUpd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:40:04.083038+00:00
-- url     : https://prove2.me/theorems/2a1297b9-64fa-5098-9f8a-1573b0cfb234
-- title:
--   R: prod X chart Upd
-- statement:
--   The R construction uses the prod X chart Upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ProjHypC.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ProjHypC.lean#L12-L19

import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical

theorem ReciprocityTheory.AnForm.R.prod_X_chartUpd (p : (k : K) → ι k) (q : Σ k, ι k) :
    (∏ k, (X ⟨k, chartUpd p q k⟩ : MvPolynomial (Σ k, ι k) ℂ)) =
      (∏ k ∈ Finset.univ.erase q.1, (X ⟨k, p k⟩ : MvPolynomial (Σ k, ι k) ℂ)) * X q := by sorry
