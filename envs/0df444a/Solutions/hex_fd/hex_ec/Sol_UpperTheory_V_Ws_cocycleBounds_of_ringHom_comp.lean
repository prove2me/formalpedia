-- Prove2me | solution 1 for UpperTheory.V.Ws.cocycleBounds_of_ringHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:05:53.790028+00:00
-- url     : https://prove2.me/submissions/0cc0d8c4-06ff-4cc0-bb29-8acfa1d6d603

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_ad.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_BaseCh
import Definitions.hex_fe.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_BoundsExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even
import Theorems.hex_cf.hex_14.Thm_UpperTheory_V_Ws_rank_le_of_linearForm_comp_mem_of_rank_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical
private theorem phi_mul {k₀ k : Type} [Field k₀] [Field k] [Algebra k₀ k] (φ : k →ₗ[k₀] k₀) (x : k₀) (y : k) :
    φ (algebraMap k₀ k x * y) = x * φ y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
private theorem zgl_phi {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) {k₀ k : Type} [Field k₀]
    [Field k] [Algebra k₀ k] (a₀ : O →+* k₀) (w : ℤ × ℤ) (z : Γ → k) (hz : z ∈ Φ.Zgl ((algebraMap k₀ k).comp a₀) w)
    (φ : k →ₗ[k₀] k₀) : (fun x => φ (z x)) ∈ Φ.Zgl a₀ w := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨h1.comp φ, fun g h => ?_, fun g h => ?_, fun h => ?_⟩
  · show φ (z (g * h)) = φ (z g) + _ * φ (z h)
    rw [h2, map_add, RingHom.comp_apply, phi_mul]
  · show φ (z g) = 0
    rw [h3 g h, map_zero]
  · show φ (z Φ.g0) = 0
    rw [h4 h, map_zero]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) (k₀ k : Type) [Field k₀] [Field k] (a₀ : O →+* k₀) (j : k₀ →+* k) (d C : ℕ), Φ.Bounds a₀ d C → Φ.Bounds (j.comp a₀) d C := by
  intro O Γ _ _ _ Φ k₀ k _ _ a₀ j d C hB
  letI : Algebra k₀ k := j.toAlgebra
  change Φ.Bounds ((algebraMap k₀ k).comp a₀) d C
  refine ⟨hB.card, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine rank_le_of_linearForm_comp_mem_of_rank_le Γ k₀ k _ _ C (hB.str w hw) ?_
    rintro z ⟨hz, n, hn⟩ φ
    refine ⟨zgl_phi Φ a₀ w z hz φ, fun v => φ (n v), fun v s hs => ?_⟩
    show φ (z s) = φ (n v) - _ * φ (n v)
    rw [hn v s hs, map_sub, RingHom.comp_apply, phi_mul]
  · exact rank_le_of_linearForm_comp_mem_of_rank_le Γ k₀ k _ _ C (hB.even w hw) fun z hz φ => zgl_phi Φ a₀ w z hz φ
  · have := rank_le_of_linearForm_comp_mem_of_rank_le Γ k₀ k _ _ (d + C) (by exact_mod_cast hB.odd w hw) fun z hz φ => zgl_phi Φ a₀ w z hz φ
    exact_mod_cast this
  · have h0 := hB.loc w hw
    rw [(sigEquiv _).rank_eq] at h0 ⊢
    have := rank_le_of_linearForm_comp_mem_of_rank_le _ k₀ k _ (sigSub fun v => Φ.Zloc ((algebraMap k₀ k).comp a₀) (Φ.Gv v) w) (d + C)
      (by exact_mod_cast h0) (by
        intro z hz φ v
        obtain ⟨h1, h2⟩ := hz v
        refine ⟨h1.comp φ, fun g h => ?_⟩
        have h3 := congrArg φ (h2 g h)
        rw [map_add, RingHom.comp_apply, phi_mul] at h3
        exact h3)
    exact_mod_cast this
end UpperTheory.V.Ws
