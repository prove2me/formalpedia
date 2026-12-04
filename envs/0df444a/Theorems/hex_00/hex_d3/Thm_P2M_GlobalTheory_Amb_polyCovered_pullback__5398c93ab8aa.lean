-- Prove2me | Theorems.hex_00.hex_d3.Thm_P2M_GlobalTheory_Amb_polyCovered_pullback__5398c93ab8aa
-- name    : P2M_GlobalTheory_Amb_polyCovered_pullback__5398c93ab8aa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:37.163484+00:00
-- url     : https://prove2.me/theorems/00d340ec-4af8-5aba-bdb8-e84a519c5058
-- title:
--   P2 M Global Theory Amb poly Covered pullback  5398c93ab8aa: P2 M Global Theory Amb poly Covered pullback  5398c93ab8aa
-- statement:
--   The P2 M Global Theory Amb poly Covered pullback  5398c93ab8aa construction uses the P2 M Global Theory Amb poly Covered pullback  5398c93ab8aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyPb.lean#L95-L115

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
variable {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) {σ τ : Type}
variable {f g} {e : Sp (MvPolynomial σ k) ⟶ X} {e' : Sp (MvPolynomial τ k) ⟶ Y}
  {he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k)}
  {he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)}

theorem P2M_GlobalTheory_Amb_polyCovered_pullback__5398c93ab8aa {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (a b : ℕ) (hf : PolyCovered f a)
    (hg : PolyCovered g b) : PolyCovered (pullback.fst f g ≫ f) (a + b) := by sorry

alias «GlobalTheory».«Amb».«polyCovered_pullback'» := P2M_GlobalTheory_Amb_polyCovered_pullback__5398c93ab8aa
