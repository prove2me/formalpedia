-- Prove2me | Theorems.hex_21.hex_76.Thm_UpperTheory_scheme_roots_of_unity_eq_locallyConstant_powers
-- name    : UpperTheory.scheme_roots_of_unity_eq_locallyConstant_powers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:34.925858+00:00
-- url     : https://prove2.me/theorems/2176877f-97f2-555f-bad4-cc2383956084
-- title:
--   Upper Theory: scheme roots of unity eq locally Constant powers
-- statement:
--   The Upper Theory construction uses the scheme roots of unity eq locally Constant powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SchemeRootsOfUnityEqLocallyConstantPowers.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SchemeRootsOfUnityEqLocallyConstantPowers.lean#L9-L40

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_dc.hex_cb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RootsOfUnityEqLocallyConstantPowersSpectrum
import Definitions.hex_1e.hex_63.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SchemeRootsOfUnityEqLocallyConstantPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.EtC UpperTheory.Et LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut LateralTheory.E.StandardEtaleChartsMultivariableHensel

theorem UpperTheory.scheme_roots_of_unity_eq_locallyConstant_powers :
    ∀ (X : Scheme.{0}) [IsAffine X] (q : ℕ) [NeZero q] (ζ : Γ(X, ⊤)), GoodRoot q ζ →
      (∀ g : LocallyConstant X (ZMod q), ∃ w : Γ(X, ⊤), w ^ q = 1 ∧ ∀ x : X, x ∉ X.basicOpen (w - ζ ^ (g x).val)) ∧
      (∀ w : Γ(X, ⊤), w ^ q = 1 → ∃ g : LocallyConstant X (ZMod q), ∀ x : X, x ∉ X.basicOpen (w - ζ ^ (g x).val)) ∧
      (∀ (a b : ZMod q) (x : X), x ∉ X.basicOpen (ζ ^ a.val - ζ ^ b.val) → a = b) ∧
      ∀ x : X, ∃ P : Ideal Γ(X, ⊤), ∀ f, f ∈ P ↔ x ∉ X.basicOpen f := by sorry
