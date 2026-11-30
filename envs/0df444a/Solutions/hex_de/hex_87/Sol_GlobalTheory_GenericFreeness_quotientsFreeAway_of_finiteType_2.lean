-- Prove2me | solution 2 for GlobalTheory.GenericFreeness.quotientsFreeAway_of_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:13:12.974125+00:00
-- url     : https://prove2.me/submissions/8a64f166-8c78-49b7-a6d2-f1444f4085f0

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe u v
variable (R : Type*) [CommRing R] [IsDomain R] (A : Type*) [CommRing A] [Algebra R A]
variable {R A}
namespace GlobalTheory.GenericFreeness
theorem _root_.solution [IsNoetherianRing A]
    (H : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      [Module.Finite A M], ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤)
    (T : Type u) [CommRing T] [Algebra A T] [hT : Algebra.FiniteType A T] :
    QuotientsFreeAway.{_, v} R A T := by
  obtain ⟨n, f, hf⟩ : ∃ (n : ℕ) (f : Fin n → T), Algebra.adjoin A (Set.range f) = ⊤ := by
    obtain ⟨s, hs⟩ := hT.out
    refine ⟨s.card, fun i => s.equivFin.symm i, ?_⟩
    rw [← hs]
    congr 1
    ext x
    simp only [Set.mem_range, SetLike.mem_coe]
    exact ⟨by rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2,
      fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  clear hT
  induction n generalizing T with
  | zero =>
    intro M _ _ _ _ _ _ _ N _
    have hsurj : Function.Surjective (algebraMap A T) := by
      intro y
      have : y ∈ Algebra.adjoin A (Set.range f) := hf ▸ Algebra.mem_top
      rw [Set.range_eq_empty, Algebra.adjoin_empty] at this
      exact Algebra.mem_bot.1 this
    haveI : Module.Finite A T := Module.Finite.of_surjective (Algebra.linearMap A T) hsurj
    haveI : Module.Finite A M := Module.Finite.trans T M
    obtain ⟨a, ha0, ha⟩ := H (M ⧸ N)
    refine ⟨a, ha0, ?_⟩
    have e1 : LinearMap.ker (N.mkQ.restrictScalars R) = N.restrictScalars R := by
      ext x
      exact Quotient.mk_eq_zero N
    exact e1 ▸ ha.comap (N.mkQ.restrictScalars R) N.mkQ_surjective
  | succ n ih =>
    let B := Algebra.adjoin A (Set.range (Fin.tail f))
    let g : Fin n → B := fun i => ⟨Fin.tail f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hg : Algebra.adjoin A (Set.range g) = ⊤ := by
      rw [← Algebra.adjoin_adjoin_coe_preimage (R := A) (s := Set.range (Fin.tail f))]
      congr 1
      ext x
      simp [g, Subtype.ext_iff]
    haveI : Algebra.FiniteType A B := ⟨⟨(Set.finite_range g).toFinset, by simpa using hg⟩⟩
    haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
    refine QuotientsFreeAway.step (B := B) (f 0) ?_ (ih B g hg)
    apply Subalgebra.restrictScalars_injective A
    rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Subalgebra.restrictScalars_top, ← hf,
      Fin.range_fin_succ, Set.union_singleton]
end GlobalTheory.GenericFreeness
