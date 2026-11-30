-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLimBij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:36:20.522963+00:00
-- url     : https://prove2.me/submissions/847bd58e-3f6d-416c-9f0a-420167f5052b

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_b9.hex_ad.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_IsOrdProj_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R} [IsAdicComplete I M] (U e : Module.End R M), (∀ k : ℕ, ∃ (Uk ek : Module.End R (M ⧸ (I ^ k • ⊤ : Submodule R M))) (n : ℕ), (∀ x, Uk (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U x)) ∧ IsOrdProj ⊥ Uk ek ∧ (∀ y, (Uk ^ n) (y - ek y) = 0) ∧ ∀ x, ek (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x)) → IsOrdProj I U e := by
  intro R _ M _ _ I _ U e h
  choose Uk ek n hU hp hn he using h
  have hz : ∀ x y : M, (∀ k : ℕ, (Submodule.Quotient.mk x : M ⧸ (I ^ k • ⊤ : Submodule R M)) = Submodule.Quotient.mk y) → x = y :=
    fun x y hxy => sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun k => by
      rw [SModEq.zero]; exact (Submodule.Quotient.eq _).1 (hxy k))
  have hi : ∀ x, e (e x) = e x := fun x => hz _ _ fun k => by
    rw [← he, ← he]; exact LinearMap.congr_fun (hp k).idem.eq _
  have hc : ∀ x, U (e x) = e (U x) := fun x => hz _ _ fun k => by
    rw [← hU, ← he, ← he, ← hU]; exact LinearMap.congr_fun (hp k).comm.eq _
  have hr : ∀ k x, (Submodule.Quotient.mk (e x) : M ⧸ (I ^ k • ⊤ : Submodule R M)) ∈ (LinearMap.range (ek k) : Set _) :=
    fun k x => ⟨_, he k x⟩
  refine ⟨LinearMap.ext hi, LinearMap.ext hc, ⟨?_, ?_, ?_⟩, fun k => ⟨n k, fun x => ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨U x, (hc x).symm⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact hz _ _ fun k => (hp k).bij.injOn (hr k x) (hr k y) (by rw [hU, hU, hxy])
  · rintro _ ⟨x, rfl⟩
    have : ∀ k : ℕ, ∃ y, (Submodule.Quotient.mk (U (e y)) : M ⧸ (I ^ k • ⊤ : Submodule R M)) = Submodule.Quotient.mk (e x) := by
      intro k
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hp k).bij.surjOn (hr k x)
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      exact ⟨y, by rw [← hU, ← he, hw]⟩
    choose y hy using this
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := fun k => e (y k)) (fun {a b} hab => by
      refine (hp a).bij.injOn (hr a _) (hr a _) ?_
      rw [hU, hU, hy a]
      exact (SModEq.mono (Submodule.smul_mono (Ideal.pow_le_pow_right hab) le_rfl) (hy b)).symm)
    have hL' : ∀ k : ℕ, (Submodule.Quotient.mk L : M ⧸ (I ^ k • ⊤ : Submodule R M)) = Submodule.Quotient.mk (e (y k)) :=
      fun k => (hL k).symm
    refine ⟨L, ⟨L, hz _ _ fun k => ?_⟩, hz _ _ fun k => ?_⟩
    · rw [← he, hL', he, hi]
    · rw [← hU, hL', hU, hy]
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      pow_intertwine (A' := R) (U' := Uk k) (f := Submodule.mkQ _) (fun x => (hU k x).symm), map_sub,
      Submodule.mkQ_apply, Submodule.mkQ_apply, ← he]
    exact hn k _
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
