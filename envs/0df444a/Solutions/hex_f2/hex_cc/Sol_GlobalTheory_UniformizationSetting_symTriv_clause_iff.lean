-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.symTriv_clause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:25:27.446542+00:00
-- url     : https://prove2.me/submissions/3e831f26-0e4a-4259-a107-038b48c5c7fb

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Theorems.hex_aa.hex_51.Thm_GlobalTheory_UniformizationSetting_nonempty_formalTorus
import Theorems.hex_42.hex_b9.Thm_GlobalTheory_UniformizationSetting_hasSymTriv_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
local notation "𝔪" => IsLocalRing.maximalIdeal V
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution (hG : IsSemiAbelian G) {P : CP G} {P₀ : CP (thickObj V 𝔪 0 G)} (h₀ : IsLevelCP 𝔪 0 P₀ P)
    (Q₀ : TQ (thickObj V 𝔪 0 G) X) :
    (∀ F : FormalTorus 𝔪 Q₀.i, F.HasSymTriv P) ↔ ∃ σ : CubTriv P₀.c Q₀.i, σ.Even :=
  ⟨fun h => (nonempty_formalTorus hG Q₀).elim fun F => (hasSymTriv_iff hG h₀ F).1 (h F),
    fun h F => (hasSymTriv_iff hG h₀ F).2 h⟩
end GlobalTheory.UniformizationSetting
