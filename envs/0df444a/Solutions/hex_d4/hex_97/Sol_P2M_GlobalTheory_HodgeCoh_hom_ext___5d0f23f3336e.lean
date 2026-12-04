-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_hom_ext___5d0f23f3336e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:48.322025+00:00
-- url     : https://prove2.me/submissions/d0eefe90-0ac6-4007-8519-5d45712ebc55

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {X : Scheme.{0}} (V : X.Opens) {G : X.Modules} {F : (V : Scheme.{0}).Modules}
    (a b : G ⟶ (Scheme.Modules.pushforward V.ι).obj F)
    (h : ∀ U : X.Opens, IsAffineOpen U → U ≤ V → ∀ x, a.app U x = b.app U x) : a = b := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext x
  refine section_ext_affine (F := F) (U := V.ι ⁻¹ᵁ U) fun W hW hWU ↦ ?_
  have hW' : IsAffineOpen (V.ι ''ᵁ W) := hW.image_of_isOpenImmersion V.ι
  have hWV : V.ι ''ᵁ W ≤ V := by
    have := (V.ι.image_le_image_iff W ⊤).2 le_top
    rwa [Scheme.Opens.ι_image_top] at this
  have hWU' : V.ι ''ᵁ W ≤ U := by
    refine ((V.ι.image_le_image_iff W _).2 hWU).trans ?_
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_le_right
  have hW2 : W ≤ V.ι ⁻¹ᵁ (V.ι ''ᵁ W) := (V.ι.preimage_image_eq W).ge
  have n : ∀ c : G ⟶ (Scheme.Modules.pushforward V.ι).obj F,
      F.presheaf.map (homOfLE hWU).op (c.app U x) =
        F.presheaf.map (homOfLE hW2).op (c.app (V.ι ''ᵁ W) (G.presheaf.map (homOfLE hWU').op x)) :=
    fun c ↦ by
      have e1 : ((Scheme.Modules.pushforward V.ι).obj F).presheaf.map (homOfLE hWU').op
          (c.app U x) = c.app (V.ι ''ᵁ W) (G.presheaf.map (homOfLE hWU').op x) :=
        (ConcreteCategory.congr_hom (c.mapPresheaf.naturality (homOfLE hWU').op) x).symm
      rw [← e1]
      change _ = F.presheaf.map (homOfLE hW2).op
        (F.presheaf.map ((TopologicalSpace.Opens.map V.ι.base).map (homOfLE hWU')).op (c.app U x))
      exact ConcreteCategory.congr_hom (F.presheaf.map_comp _ _) _
  rw [n a, n b, h _ hW' hWV]
end GlobalTheory.HodgeCoh
