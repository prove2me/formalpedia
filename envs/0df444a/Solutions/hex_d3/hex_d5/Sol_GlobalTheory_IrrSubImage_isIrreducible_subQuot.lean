-- Prove2me | solution 1 for GlobalTheory.IrrSubImage.isIrreducible_subQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:36.268154+00:00
-- url     : https://prove2.me/submissions/12aa6bc0-ebe7-48f4-bbab-093574047702

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
variable {G X : Type} [Group G] [AddCommGroup X] [Module k X]
namespace GlobalTheory.IrrSubImage
theorem _root_.solution {σ : Representation k G X} (M M' : Subrepresentation σ)
    (hlt : M' < M) (hmax : ∀ W : Subrepresentation σ, W < M → ¬ M' < W) :
    (subQuot M M').IsIrreducible := by
  obtain ⟨x, hxM, hxM'⟩ := SetLike.exists_of_lt hlt
  refine { toNontrivial := ?_, eq_bot_or_eq_top := ?_ }
  · refine ⟨⊥, ⊤, fun he => hxM' ?_⟩
    have h1 : (Submodule.Quotient.mk (⟨x, hxM⟩ : M.toSubmodule) :
        M.toSubmodule ⧸ M'.toSubmodule.comap M.toSubmodule.subtype) ∈
        (⊤ : Subrepresentation (subQuot M M')).toSubmodule := Submodule.mem_top
    rw [← he] at h1
    have h2 : (Submodule.Quotient.mk (⟨x, hxM⟩ : M.toSubmodule) :
        M.toSubmodule ⧸ M'.toSubmodule.comap M.toSubmodule.subtype) = 0 :=
      (Submodule.mem_bot k).1 h1
    exact (Submodule.Quotient.mk_eq_zero (M'.toSubmodule.comap M.toSubmodule.subtype)).1 h2
  · intro U
    let W : Subrepresentation σ :=
      ⟨(U.toSubmodule.comap (Submodule.mkQ _)).map M.toSubmodule.subtype, by
        rintro g _ ⟨m, hm, rfl⟩
        exact ⟨M.toRepresentation g m, U.apply_mem_toSubmodule g hm, rfl⟩⟩
    have hM'W : M' ≤ W := by
      intro y hy
      refine ⟨⟨y, hlt.le hy⟩, ?_, rfl⟩
      show Submodule.mkQ _ _ ∈ U.toSubmodule
      have h0 : (Submodule.Quotient.mk (⟨y, hlt.le hy⟩ : M.toSubmodule) :
          M.toSubmodule ⧸ M'.toSubmodule.comap M.toSubmodule.subtype) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hy
      rw [Submodule.mkQ_apply, h0]
      exact zero_mem _
    have hWM : W ≤ M := by
      rintro _ ⟨m, -, rfl⟩
      exact m.2
    rcases eq_or_lt_of_le hWM with h | h
    · right
      apply Subrepresentation.toSubmodule_injective
      show U.toSubmodule = ⊤
      rw [eq_top_iff]
      intro z _
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hm : (m : X) ∈ W := by rw [h]; exact m.2
      obtain ⟨m', hm', hm'm⟩ := hm
      have : m' = m := Subtype.ext hm'm
      subst this
      exact hm'
    · left
      have hW : W = M' := (eq_of_le_of_not_lt hM'W (hmax W h)).symm
      apply Subrepresentation.toSubmodule_injective
      show U.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro z hz
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hm : (m : X) ∈ W := ⟨m, hz, rfl⟩
      rw [hW] at hm
      exact (Submodule.mem_bot k).2 ((Submodule.Quotient.mk_eq_zero _).2 hm)
end GlobalTheory.IrrSubImage
