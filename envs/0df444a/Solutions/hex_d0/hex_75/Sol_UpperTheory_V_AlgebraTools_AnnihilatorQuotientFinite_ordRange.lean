-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:02.172597+00:00
-- url     : https://prove2.me/submissions/af75baa0-4770-41ff-8c44-f1cd8ec39957

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_9a.hex_7c.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordCancel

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
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R} [IsHausdorff I M] {U e : Module.End R M}, IsOrdProj I U e → LinearMap.range e = ordPart U ∧ LinearMap.ker e = nilPart I U ∧ IsCompl (ordPart U) (nilPart I U) := by
  intro R _ M _ _ I _ U e h
  have hz : ∀ z : M, (∀ k : ℕ, z ∈ (I ^ k • ⊤ : Submodule R M)) → z = 0 := fun z hz =>
    IsHausdorff.haus (I := I) inferInstance z fun k => by rw [SModEq.zero]; exact hz k
  have hc : ∀ (n : ℕ) y, (U ^ n) (e y) = e ((U ^ n) y) := fun n y =>
    LinearMap.congr_fun (h.comm.pow_left n).eq y
  have hi : ∀ y, e (e y) = e y := fun y => LinearMap.congr_fun h.idem.eq y
  have h1 : LinearMap.range e = ordPart U := by
    apply le_antisymm
    · intro x hx
      refine mem_ordPart.2 fun n => ?_
      obtain ⟨y, -, hy⟩ := (h.bij.iterate n).surjOn hx
      exact ⟨y, by rw [Module.End.coe_pow]; exact hy⟩
    · intro x hx
      refine ⟨x, (sub_eq_zero.1 (hz _ fun k => ?_)).symm⟩
      obtain ⟨n, hn⟩ := h.nil k
      obtain ⟨y, rfl⟩ := mem_ordPart.1 hx n
      rw [← hc, ← map_sub]; exact hn y
  have h2 : LinearMap.ker e = nilPart I U := by
    apply le_antisymm
    · intro x hx k
      obtain ⟨n, hn⟩ := h.nil k
      have := hn x
      rw [LinearMap.mem_ker.1 hx, sub_zero] at this
      exact ⟨n, this⟩
    · intro x hx
      refine hz _ fun k => ?_
      obtain ⟨n, hn⟩ := hx k
      refine UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordCancel h _ n _ (hi x) ?_
      rw [hc]; exact map_mem_smul_top _ _ hn
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← h2]
  exact LinearMap.IsIdempotentElem.isCompl h.idem
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
