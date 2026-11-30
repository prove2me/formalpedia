-- Prove2me | solution 1 for ThreeSumFuture.linear_projection_collision_budget
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T01:15:10.160284+00:00
-- url     : https://prove2.me/submissions/60df1254-e27d-47df-b07d-9bae2d759ba6

import Theorems.hex_30.hex_22.Thm_ThreeSumFuture_alphabet_words_in_subspace
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

private theorem fiber_count {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
    [DecidableEq K] {v : J → I → K} (hv : LinearIndependent K v) (z : J → K)
    (set : Finset (I → K)) (hset : ∀ w, w ∈ set ↔ ∀ j, ∑ i, v j i * w i = z j) :
    Fintype.card K ^ Fintype.card J * set.card = Fintype.card K ^ Fintype.card I := by
  classical
  let f : (I → K) →ₗ[K] (J → K) := LinearMap.pi (fun j => ∑ i, v j i • LinearMap.proj i)
  let g := Fintype.linearCombination K v
  have hg : Function.Surjective g.dualMap :=
    LinearMap.dualMap_surjective_of_injective hv.fintypeLinearCombination_injective
  have hf : Function.Surjective f := by
    intro target
    let ψ : Module.Dual K (J → K) := ∑ j, target j • LinearMap.proj j
    obtain ⟨φ, hφ⟩ := hg ψ
    refine ⟨fun i => φ (Pi.single i 1), ?_⟩
    funext j
    have hj := congrArg (fun F : Module.Dual K (J → K) => F (Pi.single j 1)) hφ
    have hterm : φ (v j) = target j := by
      simpa [g, ψ, LinearMap.dualMap_apply, Fintype.linearCombination_apply, Pi.single_apply] using hj
    change (∑ i, v j i • LinearMap.proj i) (fun i => φ (Pi.single i 1)) = target j
    rw [← hterm]
    have hvsum : ∑ i, v j i • (Pi.single i 1 : I → K) = v j := by
      ext i
      simp [Pi.single_apply, smul_eq_mul]
    nth_rw 2 [← hvsum]
    simp [smul_eq_mul]
  have hsame (y : J → K) : (Finset.univ.filter fun w => f w = y).card =
      (Finset.univ.filter fun w => f w = z).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf z)
  have hexact : Fintype.card (J → K) * (Finset.univ.filter fun w => f w = z).card =
      Fintype.card (I → K) := by
    calc
      _ = ∑ y : J → K, (Finset.univ.filter fun w => f w = y).card := by simp [hsame]
      _ = ∑ y : J → K, ∑ w : I → K, if f w = y then (1 : ℕ) else 0 := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ w : I → K, ∑ y : J → K, if f w = y then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp
  have hEq : (Finset.univ.filter fun w => f w = z) = set := by
    ext w
    simp [hset, f, funext_iff, smul_eq_mul]
  simpa [Fintype.card_fun, hEq] using hexact

theorem solution {K I A P : Type} [Field K] [Fintype K] [Fintype I] [Fintype A] [Fintype P]
    [Nonempty A] [DecidableEq K] [DecidableEq P] (encode : A → K)
    (hencode : Function.Injective encode) (neighbors : P → Finset (I → A))
    (k D : ℕ) (hk : 0 < k) (hD : ∀ r, (neighbors r).card ≤ D)
    (bad : Finset (I → K))
    (hbad : ∀ w ∈ bad, ∃ r z, ∃ fiber : Finset (I → A), fiber ⊆ neighbors r ∧
      Fintype.card A ^ (k - 1) < fiber.card ∧ ∀ q ∈ fiber, (∑ i, encode (q i) * w i) = z) :
    Fintype.card K ^ k * bad.card ≤
      Fintype.card P * Fintype.card K * D ^ k * Fintype.card K ^ Fintype.card I := by
  classical
  let embed (q : I → A) : I → K := fun i => encode (q i)
  let event (r : P) (z : K) (qs : Fin k → ↥(neighbors r)) : Finset (I → K) :=
    if LinearIndependent K (fun j => embed (qs j).val) then
      Finset.univ.filter (fun w => ∀ j, ∑ i, embed (qs j).val i * w i = z)
    else ∅
  have hevent (r : P) (z : K) (qs : Fin k → ↥(neighbors r)) :
      Fintype.card K ^ k * (event r z qs).card ≤ Fintype.card K ^ Fintype.card I := by
    unfold event
    split_ifs with h
    · let selected : Finset (I → K) := Finset.univ.filter
          (fun w => ∀ j, ∑ i, embed (qs j).val i * w i = z)
      change Fintype.card K ^ k * selected.card ≤ Fintype.card K ^ Fintype.card I
      have hselected (w : I → K) : w ∈ selected ↔ ∀ j : Fin k,
          ∑ i, embed (qs j).val i * w i = z := by simp [selected]
      have hcount := fiber_count h (fun _ => z) selected hselected
      simpa only [Fintype.card_fin] using hcount.le
    · simp
  let atLabel (r : P) (z : K) := Finset.univ.biUnion (event r z)
  let atPred (r : P) := (Finset.univ : Finset K).biUnion (atLabel r)
  have hcover : bad ⊆ (Finset.univ : Finset P).biUnion atPred := by
    intro w hw
    obtain ⟨r, z, fiber, hfsub, hlarge, hz⟩ := hbad w hw
    let V := Submodule.span K (embed '' (↑fiber : Set (I → A)))
    have hmem : ∀ q ∈ fiber, embed q ∈ V :=
      fun q hq => Submodule.subset_span ⟨q, hq, rfl⟩
    have hdim : k ≤ Module.finrank K V := by
      by_contra! h
      have hle : Module.finrank K V ≤ k-1 := by omega
      exact (not_le_of_gt hlarge) ((ThreeSumFuture.alphabet_words_in_subspace encode hencode V fiber hmem).trans
        (Nat.pow_le_pow_right Fintype.card_pos hle))
    obtain ⟨vec, hvec, _, hind⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq K (embed '' (↑fiber : Set (I → A)))
    choose word hword hval using hvec
    let cast := Fin.castLEEmb hdim
    let qs : Fin k → ↥(neighbors r) := fun j => ⟨word (cast j), hfsub (hword (cast j))⟩
    have hqs : LinearIndependent K (fun j => embed (qs j).val) := by
      have hx : (fun j => embed (qs j).val) = vec ∘ cast := funext fun j => hval (cast j)
      rw [hx]
      exact hind.comp cast cast.injective
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨qs, Finset.mem_univ _, ?_⟩⟩⟩
    simp only [event, hqs, if_true, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    exact hz _ (hword (cast j))
  let rate := Fintype.card K ^ k
  let runs := Fintype.card K ^ Fintype.card I
  have hlabel (r : P) (z : K) : rate * (atLabel r z).card ≤ D ^ k * runs := by
    calc
      _ ≤ rate * ∑ qs : Fin k → ↥(neighbors r), (event r z qs).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ qs : Fin k → ↥(neighbors r), rate * (event r z qs).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _qs : Fin k → ↥(neighbors r), runs := Finset.sum_le_sum fun qs _ => hevent r z qs
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hD r) _)
  have hpred (r : P) : rate * (atPred r).card ≤ Fintype.card K * D ^ k * runs := by
    calc
      _ ≤ rate * ∑ z : K, (atLabel r z).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ z : K, rate * (atLabel r z).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _z : K, D ^ k * runs := Finset.sum_le_sum fun z _ => hlabel r z
      _ = _ := by simp [Nat.mul_assoc]
  calc
    rate * bad.card ≤ rate * ((Finset.univ : Finset P).biUnion atPred).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
    _ ≤ rate * ∑ r : P, (atPred r).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ r : P, rate * (atPred r).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _r : P, Fintype.card K * D ^ k * runs := Finset.sum_le_sum fun r _ => hpred r
    _ = _ := by simp [Nat.mul_assoc, runs]
