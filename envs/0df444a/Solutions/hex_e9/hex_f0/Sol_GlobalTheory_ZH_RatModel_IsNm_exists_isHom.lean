-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsNm.exists_isHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:45.768414+00:00
-- url     : https://prove2.me/submissions/fa4552da-3db8-4c1e-81fe-01646ed084f4

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Theorems.hex_b3.hex_07.Thm_GlobalTheory_ZH_RatModel_exists_isHom_of_local
import Theorems.hex_e5.hex_31.Thm_GlobalTheory_ZH_RatModel_Div_map_mem_O_of_isIntegral
import Theorems.hex_87.hex_7b.Thm_GlobalTheory_ZH_RatModel_div_genericPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
namespace IsNm
theorem _root_.solution {J : Type} [Finite J] {t : J → Ω} (h : M.IsNm t) (hd : M'.HasDiv fun j => φ (t j))
    (hn : ∀ z, IsIntegrallyClosed (M'.O z)) : ∃ f, M.IsHom M' φ f := by
  refine exists_isHom_of_local fun z => ?_
  obtain ⟨i, hi⟩ := hd z
  have hi0 : t i ≠ 0 := (map_ne_zero φ).1 hi.1
  obtain ⟨U, hU, hD, hR⟩ := h.2 i hi0
  exact ⟨⟨_, M'.isOpen_setOf_div (fun j => φ (t j)) i⟩, U, hi, hU,
    ⟨genericPoint M.Z, hD ▸ div_genericPoint hi0⟩,
    fun x hx => mem_ringOn.2 fun w hw => Div.map_mem_O_of_isIntegral hw ((hR x).1 hx)⟩
end IsNm
end GlobalTheory.ZH.RatModel
