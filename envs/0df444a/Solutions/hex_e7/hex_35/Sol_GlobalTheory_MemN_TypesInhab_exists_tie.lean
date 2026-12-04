-- Prove2me | solution 1 for GlobalTheory.MemN.TypesInhab.exists_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:06:29.011487+00:00
-- url     : https://prove2.me/submissions/ea537fdd-f4df-4922-b127-2c189ce6f2e2

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_MemN_TypesInhab_exists_char
import Theorems.hex_3f.hex_b8.Thm_GlobalTheory_MemN_TypesInhab_twoChar_apply
import Theorems.hex_61.hex_3b.Thm_GlobalTheory_MemN_TypesInhab_goodTupleIdempotent_central_and_action
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_MemN_TypesInhab_not_good_unip
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.MemN.TypesInhab
theorem _root_.solution (T : NTypes A) (hs : ∀ k f, f.Monic ∧ f.natDegree = R.r ∧ f.coeff 0 ≠ 0 → T.eSer k f ≠ 0)
    (h : (∃ f, T.goodTuple f) ∨ ((∀ μ, what₂.eOp μ = 0) ∧ ∀ μ j, what₂.eMt μ j = 0)) :
    ∃ T' : NTypes A, T'.IdempotentMatchesAction ∧ T'.e0 = T.e0 := by
  haveI : ∀ k, NeZero (H.g k) := fun k => ⟨(H.g_prime k).ne_zero⟩
  haveI : ∀ k, Fact (H.g k).Prime := fun k => ⟨H.g_prime k⟩
  obtain ⟨hc, hm⟩ := goodTupleIdempotent_central_and_action T hs
  obtain ⟨t, ht, -, ht0⟩ := hm (fun _ _ => (X - 1) ^ R.r) fun k _ =>
    ⟨(GaloisStage.monic_unip _).1, (GaloisStage.monic_unip _).2, GaloisStage.unip_coeff_zero _ _⟩
  obtain ⟨ω₀, h0⟩ := exists_char ⟨T.e0, hc⟩ ht (ht0 (not_good_unip T))
  obtain ⟨ω₁, h1, h2⟩ : ∃ ω₁ : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g N)) →ₐ[ℂ] ℂ,
      (∀ μ, ω₁ ⟨T.e0, hc⟩ • what₂.eOp μ = what₂.eOp μ) ∧ ∀ μ j, ω₁ ⟨T.e0, hc⟩ • what₂.eMt μ j = what₂.eMt μ j := by
    rcases h with ⟨f, hf⟩ | ⟨h1, h2⟩
    · obtain ⟨s, hs0, hs1, -⟩ := hm f fun k v => (hf k).1.1 v
      obtain ⟨ω₁, h1⟩ := exists_char (1 - ⟨T.e0, hc⟩) hs0 (by
        change (1 - T.e0) * s = 0
        rw [sub_mul, one_mul, hs1 hf, sub_self])
      rw [map_sub, map_one, sub_eq_zero] at h1
      exact ⟨ω₁, fun μ => by rw [← h1, one_smul], fun μ j => by rw [← h1, one_smul]⟩
    · exact ⟨ω₀, fun μ => by rw [h1, smul_zero], fun μ j => by rw [h2, smul_zero]⟩
  let T' : NTypes A :=
    { T with
      cenAmb := fun μ => twoChar ω₁ ω₀ (what₂.eOp μ) (what₂.eOp_idem μ)
      cenMt := fun μ j => twoChar ω₁ ω₀ (what₂.eMt μ j) (what₂.eMt_idem μ j) }
  have he : T'.e0 = T.e0 := rfl
  refine ⟨T', ⟨fun μ => ?_, fun μ j => ?_⟩, he⟩
  · rw [he, NTypes.onAmb, dif_pos hc]
    change _ = twoChar ω₁ ω₀ (what₂.eOp μ) (what₂.eOp_idem μ) _
    rw [twoChar_apply, h0, zero_smul, add_zero]
    exact (h1 μ).symm
  · rw [he, NTypes.onMt, dif_pos hc]
    change _ = twoChar ω₁ ω₀ (what₂.eMt μ j) (what₂.eMt_idem μ j) _
    rw [twoChar_apply, h0, zero_smul, add_zero]
    exact (h2 μ j).symm
end GlobalTheory.MemN.TypesInhab
