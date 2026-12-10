-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.lemma_1_7
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T12:58:01.876009+00:00
-- url     : https://prove2.me/submissions/7dafe7ab-1b09-4eae-87f7-40f09c51e8cb

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl
open Finset Matrix
open scoped BigOperators

/-- Multilinear evaluation map: `F m u = ∏ i, m i (u i)`. -/
noncomputable def wordEval (d k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin k => (Fin d → ℂ)) (Word d k → ℂ) where
  toFun m := fun u => ∏ i : Fin k, m i (u i)
  map_update_add' := by
    classical
    intro inst m i x y
    funext u
    have key : ∀ z : Fin d → ℂ, (∏ j : Fin k, Function.update m i z j (u j)) =
        (∏ j ∈ Finset.univ.erase i, m j (u j)) * z (u i) := by
      intro z
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update m i z j (u j)) (Finset.mem_univ i), mul_comm]
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rw [Function.update_of_ne hj]
      · rw [Function.update_self]
    simp only [Pi.add_apply]
    rw [key (x+y), key x, key y, Pi.add_apply, mul_add]
  map_update_smul' := by
    classical
    intro inst m i r x
    funext u
    have key : ∀ z : Fin d → ℂ, (∏ j : Fin k, Function.update m i z j (u j)) =
        (∏ j ∈ Finset.univ.erase i, m j (u j)) * z (u i) := by
      intro z
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update m i z j (u j)) (Finset.mem_univ i), mul_comm]
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rw [Function.update_of_ne hj]
      · rw [Function.update_self]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [key (r • x), key x, Pi.smul_apply, smul_eq_mul]
    ring


/-- Polarization for `wordEval`: alternating sum of pure tensors = symmetrization. -/
theorem wordEval_polarization (d k : ℕ) (m : Fin k → (Fin d → ℂ)) :
    ∑ S : Finset (Fin k), (-1 : ℂ) ^ #S • tensorPowVec k (∑ i ∈ Sᶜ, m i) =
      ∑ σ : Equiv.Perm (Fin k), wordEval d k (fun i => m (σ i)) := by
  classical
  have expand : ∀ S : Finset (Fin k), (-1 : ℂ) ^ #S • tensorPowVec k (∑ i ∈ Sᶜ, m i) =
      ∑ g : Fin k → Fin k, if Finset.image g Finset.univ ⊆ Sᶜ then
        (-1 : ℂ) ^ #S • wordEval d k (fun i => m (g i)) else 0 := by
    intro S
    have hdiag : ∀ v : Fin d → ℂ, wordEval d k (fun _ => v) = tensorPowVec k v := by
      intro v; funext u; rfl
    rw [← hdiag (∑ i ∈ Sᶜ, m i)]
    rw [(wordEval d k).map_sum_finset (fun _i j => m j) (fun _ => Sᶜ), Finset.smul_sum]
    rw [show Fintype.piFinset (fun _ : Fin k => Sᶜ) =
        {g ∈ (Finset.univ : Finset (Fin k → Fin k)) | Finset.image g Finset.univ ⊆ Sᶜ} from ?_]
    · rw [Finset.sum_filter]
    · ext g
      simp [Fintype.mem_piFinset, Finset.image_subset_iff]
  have collapse : ∀ g : Fin k → Fin k, (∑ S : Finset (Fin k), if Finset.image g Finset.univ ⊆ Sᶜ then
      (-1 : ℂ) ^ #S • wordEval d k (fun i => m (g i)) else 0) =
      (if Function.Bijective g then (1 : ℂ) else 0) • wordEval d k (fun i => m (g i)) := by
    intro g
    have hiff : (Finset.image g Finset.univ)ᶜ = ∅ ↔ Function.Bijective g := by
      rw [Finset.compl_eq_empty_iff]
      refine Iff.trans ?_ (Finite.surjective_iff_bijective (f := g))
      simp [Finset.eq_univ_iff_forall, Finset.mem_image, Function.Surjective]
    have hfilter : {S ∈ (Finset.univ : Finset (Finset (Fin k))) | Finset.image g Finset.univ ⊆ Sᶜ} =
        (Finset.image g Finset.univ)ᶜ.powerset := by
      ext S
      simp [Finset.mem_powerset, Finset.subset_compl_comm]
    have hpow : ∀ (s : Finset (Fin k)), ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card =
        if s = ∅ then 1 else 0 := by
      intro s
      have h := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := s))
      push_cast at h
      exact h
    rw [← Finset.sum_filter, hfilter, ← Finset.sum_smul, hpow]
    exact congrArg (fun r : ℂ => r • wordEval d k (fun i => m (g i))) (if_congr hiff rfl rfl)
  have unweight : ∀ g : Fin k → Fin k, (if Function.Bijective g then (1 : ℂ) else 0) •
      wordEval d k (fun i => m (g i)) = if Function.Bijective g then wordEval d k (fun i => m (g i)) else 0 := by
    intro g
    split <;> simp
  rw [Finset.sum_congr rfl fun S _ => expand S, Finset.sum_comm,
    Finset.sum_congr rfl fun g _ => (collapse g).trans (unweight g), ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin k)) _ => (σ : Fin k → Fin k))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun σ _ τ _ h => Equiv.coe_fn_injective h) (fun g hg => ?_) fun σ _ => rfl).symm
  exact ⟨Equiv.ofBijective g (Finset.mem_filter.mp hg).2, Finset.mem_univ _, rfl⟩

@[simp] theorem wordEval_apply (d k : ℕ) (m : Fin k → (Fin d → ℂ)) (u : Word d k) :
    wordEval d k m u = ∏ i : Fin k, m i (u i) := rfl

theorem permOp_toLin'_apply (d k : ℕ) (π : Equiv.Perm (Fin k)) (x : Word d k → ℂ) (i : Word d k) :
    (Matrix.toLin' (permOp d k π) x) i = x (i ∘ π) := by
  classical
  simp only [Matrix.toLin'_apply, Matrix.mulVec, permOp, dotProduct]
  rw [Finset.sum_eq_single (i ∘ π)]
  · rw [if_pos]
    · simp
    · funext t
      simp [Function.comp_apply]
  · intro j _ hne
    rw [if_neg]
    · simp
    · intro h
      apply hne
      funext t
      have h2 := congrFun h (π t)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h2
      exact h2.symm
  · simp

theorem symmOp_eq (d k : ℕ) (x : Word d k → ℂ) (i : Word d k) :
    (Matrix.toLin' (((Nat.factorial k : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin k), permOp d k π) x) i =
      ((Nat.factorial k : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k), x (i ∘ π) := by
  classical
  have hsum : Matrix.toLin' (∑ π : Equiv.Perm (Fin k), permOp d k π) =
      ∑ π : Equiv.Perm (Fin k), Matrix.toLin' (permOp d k π) := map_sum _ _ _
  have hsmul : Matrix.toLin' (((Nat.factorial k : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin k), permOp d k π) =
      ((Nat.factorial k : ℂ))⁻¹ • Matrix.toLin' (∑ π : Equiv.Perm (Fin k), permOp d k π) := map_smul _ _ _
  rw [hsmul, hsum]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  have h := permOp_toLin'_apply d k π x i
  rwa [Matrix.toLin'_apply] at h


theorem lemma_1_7_aux (d k : ℕ) :
    LinearMap.range (Matrix.toLin'
        (((Nat.factorial k : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin k), permOp d k π)) =
      Submodule.span ℂ (Set.range fun v : Fin d → ℂ => tensorPowVec k v) := by
  classical
  set S := Matrix.toLin' (((Nat.factorial k : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin k), permOp d k π) with hS
  have hkne : ((Nat.factorial k : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hS_apply : ∀ (x : Word d k → ℂ) (i : Word d k),
      (S x) i = ((Nat.factorial k : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k), x (i ∘ π) := fun x i => symmOp_eq d k x i
  refine le_antisymm ?_ ?_
  · -- range ≤ span pure: suffices on basis words
    rintro _ ⟨x, rfl⟩
    -- x = ∑ w, x w • Pi.single w 1  (basisVec)
    have hx : x = ∑ w : Word d k, x w • basisVec w := by
      funext u
      rw [Finset.sum_apply]
      simp [basisVec, Pi.single_apply, Finset.sum_ite_eq']
    rw [hx, map_sum]
    apply Submodule.sum_mem
    intro w _
    rw [map_smul]
    apply Submodule.smul_mem
    -- S (basisVec w) ∈ span pure, via polarization with m i = Pi.single (w i) 1
    set m : Fin k → (Fin d → ℂ) := fun i => Pi.single (w i) 1 with hm
    have hpol := wordEval_polarization d k m
    -- LHS of hpol is in span pure (each term is scalar • pure tensor)
    have hLHS : (∑ S_1 : Finset (Fin k), (-1 : ℂ) ^ #S_1 • tensorPowVec k (∑ i ∈ S_1ᶜ, m i)) ∈
        Submodule.span ℂ (Set.range fun v : Fin d → ℂ => tensorPowVec k v) := by
      apply Submodule.sum_mem
      intro S_1 _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [hpol] at hLHS
    -- RHS: ∑ σ, wordEval (m ∘ σ) ; relate to S (basisVec w): pointwise = ∑ σ, basisVec (w ∘ σ) σ? wordEval (fun i => Pi.single (w (σ i)) 1) u = ∏ i, (if w (σ i) = u i then 1 else 0) = if w ∘ σ = u then 1 else 0 = basisVec (w ∘ σ) u... careful composition orientation
    have hRHS : (∑ σ : Equiv.Perm (Fin k), wordEval d k (fun i => m (σ i))) =
        ((Nat.factorial k : ℂ)) • (S (basisVec w)) := by
      funext u
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hS_apply, Finset.sum_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin k),
          wordEval d k (fun i => m (σ i)) u = basisVec w (u ∘ (σ⁻¹ : Equiv.Perm (Fin k))) := by
        intro σ
        simp only [wordEval_apply, hm, basisVec, Pi.single_apply]
        by_cases h : u = w ∘ σ
        · rw [if_pos]
          · rw [Finset.prod_eq_one]
            intro i _
            have hi : w (σ i) = u i := by
              have := congrFun h i
              simpa using this.symm
            simp [hi.symm]
          · funext t
            have ht := congrFun h (σ⁻¹ t)
            simpa using ht
        · have h2 : ¬ (u ∘ (σ⁻¹ : Equiv.Perm (Fin k)) = w) := by
            intro hcontra
            apply h
            funext t
            have ht := congrFun hcontra (σ t)
            simpa using ht
          rw [if_neg h2]
          rw [Finset.prod_eq_zero_iff]
          rw [funext_iff] at h
          push Not at h
          obtain ⟨i, hi⟩ := h
          refine ⟨i, Finset.mem_univ i, ?_⟩
          simp only [Function.comp_apply] at hi
          simp [hi]
      rw [Finset.sum_congr rfl fun σ _ => hterm σ]
      rw [mul_inv_cancel_left₀ hkne]
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) (fun π => basisVec w (u ∘ π))
    rw [hRHS] at hLHS
    have : S (basisVec w) = ((Nat.factorial k : ℂ))⁻¹ • (((Nat.factorial k : ℂ)) • (S (basisVec w))) := by
      rw [smul_smul, inv_mul_cancel₀ hkne, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hLHS
  · -- span pure ≤ range S: pure tensors are fixed by S
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    refine ⟨tensorPowVec k v, ?_⟩
    funext i
    rw [hS_apply]
    have hconst : ∀ π : Equiv.Perm (Fin k), tensorPowVec k v (i ∘ π) = tensorPowVec k v i := by
      intro π
      simp only [tensorPowVec, Function.comp_apply]
      exact Equiv.prod_comp π (fun m => v (i m))
    simp only [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
    simp [hkne, smul_eq_mul, ← Nat.cast_smul_eq_nsmul]



end BipartiteQS.SchurWeyl

theorem solution (d k : ℕ) :
    LinearMap.range (Matrix.toLin'
        (((Nat.factorial k : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin k),
          BipartiteQS.SchurWeyl.permOp d k π)) =
      Submodule.span ℂ (Set.range fun v : Fin d → ℂ =>
        BipartiteQS.SchurWeyl.tensorPowVec k v) :=
  BipartiteQS.SchurWeyl.lemma_1_7_aux d k
