-- Prove2me | solution 1 for LinMatroidSecretary.Online.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:21.880454+00:00
-- url     : https://prove2.me/submissions/066d316a-baf8-4717-8b35-0e05f55b212f

import Mathlib
import Definitions.hex_7b.hex_62.Def_LinMatroidSecretary_Online_DimensionLP

open LinMatroidSecretary.Online

namespace ALGl5

theorem finrank_sup_span_of_not_mem {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S : Submodule F V) (x : V) (hx : x ∉ S) :
    Module.finrank F ↥(S ⊔ Submodule.span F {x}) = Module.finrank F ↥S + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ S.zero_mem)
  have hdis : S ⊓ Submodule.span F {x} = ⊥ := by
    rw [← disjoint_iff, Submodule.disjoint_span_singleton]
    intro h; exact absurd h hx
  have := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F {x})
  rw [hdis, finrank_bot, finrank_span_singleton hx0] at this
  omega

theorem finrank_sup_span_of_mem {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (S : Submodule F V) (x : V) (hx : x ∈ S) :
    S ⊔ Submodule.span F {x} = S := by
  rw [sup_eq_left, Submodule.span_le]; simpa using hx

end ALGl5

open Classical in
theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (e : ι) (W : Submodule F (Fin d → F)) (hW : v e ∉ W)
    (L : Submodule F (Fin d → F)) :
    Delta v e W L = if v e ∈ W ⊔ L then 1 else 0 := by
  unfold Delta dimInter
  have h3 := ALGl5.finrank_sup_span_of_not_mem W (v e) hW
  set s := Submodule.span F {v e}
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ s) L
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W L
  have hc : W ⊔ s ⊔ L = (W ⊔ L) ⊔ s := by
    rw [sup_assoc, sup_comm s L, ← sup_assoc]
  rw [hc] at h1
  split_ifs with hm
  · rw [ALGl5.finrank_sup_span_of_mem _ _ hm] at h1
    have : Module.finrank F ↥((W ⊔ s) ⊓ L) = Module.finrank F ↥(W ⊓ L) + 1 := by omega
    rw [this]; push_cast; ring
  · rw [ALGl5.finrank_sup_span_of_not_mem _ _ hm] at h1
    have : Module.finrank F ↥((W ⊔ s) ⊓ L) = Module.finrank F ↥(W ⊓ L) := by omega
    rw [this]; ring
