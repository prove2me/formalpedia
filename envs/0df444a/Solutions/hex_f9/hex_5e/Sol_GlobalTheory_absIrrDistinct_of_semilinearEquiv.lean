-- Prove2me | solution 1 for GlobalTheory.absIrrDistinct_of_semilinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:32.457572+00:00
-- url     : https://prove2.me/submissions/27d28f09-8e4b-4cd9-9299-ec5664d58337

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_09.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {k L Γ V V' : Type} [Field k] [Field L] [Group Γ]
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module L V']
    {σ : k →+* L} {τ : L →+* k} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (ρ : Representation k Γ V) (ρ' : Representation L Γ V') (E : V ≃ₛₗ[σ] V')
    (hE : ∀ g v, E (ρ g v) = ρ' g (E v)) (h : AbsIrrDistinct ρ) : AbsIrrDistinct ρ' := by
  obtain ⟨ι, hι, hd, Vs, hs, hint, hne, hspan, hdist⟩ := h
  have hs' : ∀ j, Stable ρ' ((Vs j).map (E : V →ₛₗ[σ] V')) := by
    rintro j g _ ⟨v, hv, rfl⟩
    exact ⟨ρ g v, hs j g v hv, hE g v⟩
  have hcomm : ∀ j g (v : Vs j), E.submoduleMap (Vs j) ((ρ g).restrict (hs j g) v)
      = (ρ' g).restrict (hs' j g) (E.submoduleMap (Vs j) v) := by
    intro j g v
    apply Subtype.ext
    exact hE g v
  refine ⟨ι, hι, hd, fun j => (Vs j).map (E : V →ₛₗ[σ] V'), hs', ?_, ?_, ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    refine ⟨hint.1.map_orderIso (Submodule.orderIsoMapComap E), ?_⟩
    rw [← Submodule.map_iSup, hint.2, Submodule.map_top, LinearEquiv.range]
  · intro j hj
    exact hne j ((Submodule.orderIsoMapComap E).injective (by simpa using hj))
  · intro j
    have hc : ∀ g, (E.submoduleMap (Vs j)).conj ((ρ g).restrict (hs j g))
        = (ρ' g).restrict (hs' j g) := by
      intro g
      ext1 w
      obtain ⟨v, rfl⟩ := (E.submoduleMap (Vs j)).surjective w
      rw [← hcomm]
      simp [LinearEquiv.conj_apply]
    have h1 := congrArg (Submodule.map ((E.submoduleMap (Vs j)).conj : Module.End k (Vs j) →ₛₗ[σ]
      Module.End L ((Vs j).map (E : V →ₛₗ[σ] V')))) (hspan j)
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h1
    rw [← h1]
    congr 2
    funext g
    exact (hc g).symm
  · intro j j' hjj e he
    refine hdist j j' hjj
      (((E.submoduleMap (Vs j)).trans e).trans (E.submoduleMap (Vs j')).symm) ?_
    intro g v
    apply (E.submoduleMap (Vs j')).injective
    rw [hcomm]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hcomm, he]
end GlobalTheory
