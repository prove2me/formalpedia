-- Prove2me | Theorems.hex_23.hex_5c.Thm_GlobalTheory_Cris_ev_comp
-- name    : GlobalTheory.Cris.ev_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:10:34.613098+00:00
-- url     : https://prove2.me/theorems/235c57b6-c066-4b35-828a-9b1cc0634909
-- title:
--   Cris: ev comp
-- statement:
--   The Cris construction uses the ev comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Pullback1MemHodgeFiltration.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Pullback1MemHodgeFiltration.lean#L195-L196

import Mathlib
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_95.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Pullback1MemHodgeFiltration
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.Cris
open CatCoh
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {X X' X'' : Scheme.{0}}
attribute [instance] Thick.ring Thick.alg Thick.ring₀

theorem GlobalTheory.Cris.ev_comp {γ : DividedPowers I} {s : X ⟶ Sp R} (f : Z1 (O γ s)) {T T' T'' : Thick γ s}
    (φ : T ⟶ T') (ψ : T' ⟶ T'') : ev f (φ ≫ ψ) = ψ.φ (ev f φ) + ev f ψ := by sorry
