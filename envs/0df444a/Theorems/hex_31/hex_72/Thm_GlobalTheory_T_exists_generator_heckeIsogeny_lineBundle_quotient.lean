-- Prove2me | Theorems.hex_31.hex_72.Thm_GlobalTheory_T_exists_generator_heckeIsogeny_lineBundle_quotient
-- name    : GlobalTheory.T.exists_generator_heckeIsogeny_lineBundle_quotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:31:13.858156+00:00
-- url     : https://prove2.me/theorems/3172831c-f64f-5120-86f8-3883e4e98fde
-- title:
--   T: exists generator hecke Isogeny line Bundle quotient
-- statement:
--   The T construction uses the exists generator hecke Isogeny line Bundle quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement.lean#L9-L10

import Mathlib
import Definitions.hex_32.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGeneratorHeckeIsogenyLineBundleQuotient
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HkLiftIsPullback
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_generator_heckeIsogeny_lineBundle_quotient : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (P : Ideal (𝓞 E)) (p i : ℕ) (Z : Corr Xo P p i) (T : Type) [CommRing T] (h : Sp T ⟶ Z.Hk) (x x' : Sp T ⟶ Xo.X) (hx : x = h ≫ Z.π₁) (hx' : x' = h ≫ Z.π₂), ∃ β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP (hkMap Z hx hx') ((p : ℤ) ^ 2)), β.IsGen := by sorry
