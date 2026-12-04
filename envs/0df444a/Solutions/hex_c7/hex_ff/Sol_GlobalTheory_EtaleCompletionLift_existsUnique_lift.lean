-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.existsUnique_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:41:16.95432+00:00
-- url     : https://prove2.me/submissions/dbbdd6a2-0e7a-4a1d-88f1-e6e701cf73e5

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_EtaleCompletionLift_etale_quotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
variable {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [Algebra O S]
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution (hm : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S) [Module.Flat O S]
    [Module.Finite O (S ⧸ maximalIdeal S)] [Algebra.FormallyUnramified O (S ⧸ maximalIdeal S)] (n : ℕ)
    {B : Type} [CommRing B] (χ : O →+* B) (hχ : ∀ x ∈ maximalIdeal O ^ (n + 1), χ x = 0) (K : Ideal B)
    (hK : IsNilpotent K) (g : S →+* B ⧸ K) (hg : g.comp (algebraMap O S) = (Ideal.Quotient.mk K).comp χ) :
    ∃! F : S →+* B, F.comp (algebraMap O S) = χ ∧ (Ideal.Quotient.mk K).comp F = g := by
  have := etale_quotient hm n
  set I := maximalIdeal O ^ (n + 1)
  letI : Algebra (O ⧸ I) B := (Ideal.Quotient.lift I χ hχ).toAlgebra
  have desc : ∀ {C : Type} [CommRing C] [Algebra (O ⧸ I) C] (f : S →+* C),
      (∀ x, f (algebraMap O S x) = algebraMap (O ⧸ I) C (Ideal.Quotient.mk I x)) →
      ∃ f' : (S ⧸ I.map (algebraMap O S)) →ₐ[O ⧸ I] C, ∀ x, f' (Ideal.Quotient.mk _ x) = f x := by
    intro C _ _ f hf
    have h0 : I.map (algebraMap O S) ≤ RingHom.ker f := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change f (algebraMap O S x) = 0
      rw [hf, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    refine ⟨⟨Ideal.Quotient.lift _ f fun a ha => h0 ha, fun r => ?_⟩, fun x => rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hf r
  obtain ⟨g', hg'⟩ := desc g fun x => congr($hg x)
  let F := Algebra.FormallySmooth.lift K hK g'
  refine ⟨F.toRingHom.comp (Ideal.Quotient.mk _), ⟨RingHom.ext fun x => ?_, RingHom.ext fun x => ?_⟩, ?_⟩
  · exact F.commutes (Ideal.Quotient.mk I x)
  · exact (Algebra.FormallySmooth.mk_lift K hK g' _).trans (hg' x)
  · rintro G ⟨h1, h2⟩
    obtain ⟨G', hG'⟩ := desc G fun x => congr($h1 x)
    have : G' = F := Algebra.FormallyUnramified.ext K hK fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Algebra.FormallySmooth.mk_lift K hK g', hg', hG']
      exact congr($h2 x)
    ext x
    rw [← hG', this]
    rfl
end GlobalTheory.EtaleCompletionLift
