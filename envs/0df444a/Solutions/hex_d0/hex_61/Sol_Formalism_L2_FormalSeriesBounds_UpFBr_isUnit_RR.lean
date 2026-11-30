-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.isUnit_RR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:43.773376+00:00
-- url     : https://prove2.me/submissions/0544976b-e83e-43c3-8fce-d1741dd3605a

import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Definitions.hex_4a.hex_28.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrEF
import Definitions.hex_d1.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPlB
import Definitions.hex_05.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePEmbIntSt
import Definitions.hex_90.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_CharacterHypothesisUnramified
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds CharacteristicFromRanks ValuationFitting
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution {x : V.RR} (hx : V.v (x : C) = 0) : IsUnit x := by
  have hx0 : (x : C) ≠ 0 := by
    intro h
    rw [h, V.v.map_zero] at hx
    exact WithTop.top_ne_zero hx
  have hi : V.Ge 0 ((x : C)⁻¹) := by
    have h1 : V.v ((x : C) * (x : C)⁻¹) = 0 := by rw [mul_inv_cancel₀ hx0, V.v.map_one]
    rw [V.v.map_mul, hx, zero_add] at h1
    unfold VF.Ge
    rw [h1]
    rfl
  exact IsUnit.of_mul_eq_one (⟨(x : C)⁻¹, hi⟩ : V.RR) (Subtype.ext (mul_inv_cancel₀ hx0))
end Formalism.L2.FormalSeriesBounds.UpFBr
