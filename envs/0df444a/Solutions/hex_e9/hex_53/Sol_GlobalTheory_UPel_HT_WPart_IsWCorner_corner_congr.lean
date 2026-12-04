-- Prove2me | solution 1 for GlobalTheory.UPel.HT.WPart.IsWCorner.corner_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:57:56.197209+00:00
-- url     : https://prove2.me/submissions/0e0e27bc-6e63-4202-8044-847966beab89

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Theorems.hex_8b.hex_95.Thm_GlobalTheory_UPel_HT_WPart_IsWCorner_rH_eq
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type} [Ring Λ] {Ow : Type} [CommRing Ow] {n : ℕ} [NeZero n] {T : Type} [CommRing T]
  [Algebra Ow T]
namespace GlobalTheory.UPel.HT.WPart
namespace IsWCorner
theorem _root_.solution {πw : Λ →+* Matrix (Fin n) (Fin n) Ow} {E : Λ} {G : PDivGroup p T}
    {ρ : PDivGroup.Action Λ G} {H : VarpiDivModule p Ow T} {iH : H.G ⟶ G} {rH : G ⟶ H.G}
    (h : IsWCorner πw E ρ H iH rH) {c c' : Λ} (hc : πw c = πw c') :
    iH ≫ (ρ c : G ⟶ G) ≫ rH = iH ≫ (ρ c' : G ⟶ G) ≫ rH := by
  have key : ∀ d : Λ, (ρ d : G ⟶ G) ≫ rH = (ρ (E * d) : G ⟶ G) ≫ rH := fun d => by
    rw [map_mul, End.mul_def, Category.assoc, h.rH_eq]
  have e : E * c = E * c' := by
    have := h.2.2.1 (c - c') (by rw [RingHom.mem_ker, map_sub, hc, sub_self])
    rwa [mul_sub, sub_eq_zero] at this
  rw [key c, key c', e]
end IsWCorner
end GlobalTheory.UPel.HT.WPart
