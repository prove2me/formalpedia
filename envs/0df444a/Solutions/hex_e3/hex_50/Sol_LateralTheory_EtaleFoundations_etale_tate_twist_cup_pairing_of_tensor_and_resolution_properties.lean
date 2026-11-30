-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_cup_pairing_of_tensor_and_resolution_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:31.373848+00:00
-- url     : https://prove2.me/submissions/63c0b4a4-8072-429c-b19a-39f02362ab1c

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_b7.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionPairingCupUnique
import Definitions.hex_51.hex_61.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistCupPairingOfTensorAndResolutionPro
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (h1 : twpair_tens_ex) (h2 : twpair_tens_univ) (h3 : twpair_tens_twres)
    (h4 : twpair_twres_ext) (h5 : twpair_cup_compat) (h6 : twpair_zc_fun) : LateralTheory.EtaleFoundations.EtaleTwistResolutionPairingCupUnique := by
  intro q _ i j
  obtain ⟨T, τ, hτ⟩ := h1 (ZMod q) (res _ (tw q i)) (res _ (tw q j))
  have hT := h3 q i j (i + j) rfl _ _ (h4 q i).1 (h4 q j).1 (h4 q j).2.1 τ hτ
  obtain ⟨⟨u, hu⟩, hhom⟩ := (h4 q (i + j)).2.2 _ hT
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, hν⟩ := (h2 (ZMod q) τ hτ).2.2 u
    apply pick_spec
    refine ⟨ν, fun U ζ => ?_⟩
    have := hν U 0 0 0 (add_zero 0) (resGen i ζ) (resGen j ζ)
    rw [← hu U ζ, this]
    rfl
  · intro k hk μ ν hμ hν E n m w h
    subst hk
    obtain ⟨uμ, huμ, -⟩ := (h2 (ZMod q) τ hτ).1 μ (𝟙 _) (𝟙 _)
    obtain ⟨uν, huν, -⟩ := (h2 (ZMod q) τ hτ).1 ν (𝟙 _) (𝟙 _)
    have hgen : ∀ U ζ, Sec.map (uμ.f 0) (τ.mul U 0 0 0 (add_zero 0) (resGen i ζ) (resGen j ζ)) =
        Sec.map (uν.f 0) (τ.mul U 0 0 0 (add_zero 0) (resGen i ζ) (resGen j ζ)) := by
      intro U ζ
      rw [huμ U 0 0 0 (add_zero 0), huν U 0 0 0 (add_zero 0)]
      exact (hμ U ζ).trans (hν U ζ).symm
    have hh := hhom uμ uν hgen
    have hp := ((h6 (ZMod q)).2.2.2.2 uμ uν hh ((chains (ZMod q)).obj E) w).2
    have hid := (h6 (ZMod q)).1
    ext a b
    have e1 := h5 (ZMod q) τ μ (𝟙 _) (𝟙 _) uμ huμ E h a b
    have e2 := h5 (ZMod q) τ ν (𝟙 _) (𝟙 _) uν huν E h a b
    rw [(hid _ _ n a).2, (hid _ _ m b).2] at e1 e2
    rw [← e1, ← e2, hp]
end LateralTheory.EtaleFoundations
