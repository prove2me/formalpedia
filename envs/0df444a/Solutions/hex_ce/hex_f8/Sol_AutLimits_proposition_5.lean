-- Prove2me | solution 1 for AutLimits.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:25:15.093059+00:00
-- url     : https://prove2.me/submissions/ab3e7549-c604-45f2-b026-05bcfb248964

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise
namespace AutLimits

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma sd_inl (π : Equiv.Perm Q) (u : BVec Q) (i : Q) :
    (selfDualMat π *ᵥ u) (Sum.inl (π i)) = u (Sum.inr i) := by
  unfold selfDualMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id, cH]
  simp [ite_mul]

lemma sd_inr (π : Equiv.Perm Q) (u : BVec Q) (i : Q) :
    (selfDualMat π *ᵥ u) (Sum.inr (π i)) = u (Sum.inl i) := by
  unfold selfDualMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id, cH]
  simp [ite_mul]

lemma symp_eq (v w : BVec Q) :
    symp v w = ∑ i, (v (Sum.inl i) * w (Sum.inr i) + v (Sum.inr i) * w (Sum.inl i)) := by
  unfold symp sympForm omegaMat
  rw [Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [Matrix.one_apply, Finset.sum_add_distrib, mul_comm]

lemma sd_symp (π : Equiv.Perm Q) (v w : BVec Q) :
    symp (selfDualMat π *ᵥ v) (selfDualMat π *ᵥ w) = symp v w := by
  rw [symp_eq, symp_eq]
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sd_inl, sd_inr, sd_inl, sd_inr]; ring

lemma sd_inj (π : Equiv.Perm Q) (v : BVec Q) (h : selfDualMat π *ᵥ v = 0) : v = 0 := by
  funext p
  rcases p with i | i
  · have := congrFun h (Sum.inr (π i)); rw [sd_inr] at this; simpa using this
  · have := congrFun h (Sum.inl (π i)); rw [sd_inl] at this; simpa using this


lemma symp_comm (v w : BVec Q) : symp v w = symp w v := by
  rw [symp_eq, symp_eq]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma symp_sum_left {ι : Type} [Fintype ι] (g : ι → ZMod 2) (w : ι → BVec Q) (u : BVec Q) :
    symp (∑ a, g a • w a) u = ∑ a, g a * symp (w a) u := by
  simp [symp, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

lemma omega_swap (a b : Fin k ⊕ Fin k) :
    omegaMat (Fin k) a (Sum.swap b) = if a = b then 1 else 0 := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [omegaMat, Matrix.one_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]

lemma sympForm_nd : (sympForm Q).Nondegenerate := by
  unfold sympForm
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  have h : omegaMat Q * omegaMat Q = 1 := by
    unfold omegaMat
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0] at this
  simp at this

lemma lin_indep {C : StabilizerCode Q k} (L : LogicalBasis C) : LinearIndependent (ZMod 2) L.vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a0
  have := congrArg (fun v => symp v (L.vec (Sum.swap a0))) hg
  simp only [symp_sum_left, L.symp_vec, omega_swap] at this
  simpa [symp] using this

lemma KL {C : StabilizerCode Q k} (L : LogicalBasis C) (v : BVec Q)
    (hv : v ∈ sympPerp C.space) (h : ∀ b, symp v (L.vec b) = 0) : v ∈ C.space := by
  set S := Submodule.span (ZMod 2) (Set.range L.vec) with hS
  have hSdim : Module.finrank (ZMod 2) S = 2 * k := by
    rw [hS, finrank_span_eq_card (lin_indep L)]; simp [two_mul]
  have hCperp : ∀ c ∈ C.space, ∀ b, symp c (L.vec b) = 0 := by
    intro c hc b
    have := L.mem_perp b
    simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at this
    exact this c hc
  have hinf : C.space ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro c ⟨hc, hcS⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hcS
    have hg0 : ∀ a, g a = 0 := by
      intro a0
      have := hCperp c hc (Sum.swap a0)
      rw [← hg] at this
      simp only [symp_sum_left, L.symp_vec, omega_swap] at this
      simpa using this
    have : c = 0 := by rw [← hg]; simp [hg0]
    simp [this]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq C.space S
  rw [hinf, finrank_bot, add_zero] at hsup
  have hV : Module.finrank (ZMod 2) (BVec Q) = 2 * Fintype.card Q := by
    simp [two_mul]
  have hdim := LinearMap.BilinForm.finrank_orthogonal (sympForm_nd (Q := Q)) (C.space ⊔ S)
  have hle : C.space ≤ (sympForm Q).orthogonal (C.space ⊔ S) := by
    intro c hc
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hs
    have e1 : symp a c = 0 := C.isotropic a ha c hc
    have e2 : symp s c = 0 := by
      rw [← hg]
      simp only [symp_sum_left]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [symp_comm, hCperp c hc]; simp
    show symp (a + s) c = 0
    simp only [symp, map_add, LinearMap.add_apply] at e1 e2 ⊢
    rw [e1, e2]; simp
  have := Submodule.eq_of_le_of_finrank_eq hle (by
    have := C.finrank_add
    omega)
  have hmem : v ∈ (sympForm Q).orthogonal (C.space ⊔ S) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hs
    have e1 : symp a v = 0 := by
      have := hv
      simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at this
      exact this a ha
    have e2 : symp s v = 0 := by
      rw [← hg]
      simp only [symp_sum_left]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [symp_comm, h b]; simp
    show symp (a + s) v = 0
    simp only [symp, map_add, LinearMap.add_apply] at e1 e2 ⊢
    rw [e1, e2]; simp
  rw [this]; exact hmem

lemma sd_back {C : StabilizerCode Q k} (π : Equiv.Perm Q) (hP : Preserves C (selfDualMat π))
    (v : BVec Q) (hv : selfDualMat π *ᵥ v ∈ C.space) : v ∈ C.space := by
  have : selfDualMat π *ᵥ v ∈ C.space.map (Matrix.toLin' (selfDualMat π)) := by
    rw [show C.space.map (Matrix.toLin' (selfDualMat π)) = C.space from hP]; exact hv
  obtain ⟨u, hu, hu'⟩ := this
  have h2 : selfDualMat π *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub]; simp at hu'; rw [hu']; simp
  have := sd_inj π _ h2
  have : u = v := sub_eq_zero.1 this
  rw [← this]; exact hu

lemma sd_fwd {C : StabilizerCode Q k} (π : Equiv.Perm Q) (hP : Preserves C (selfDualMat π))
    (c : BVec Q) (hc : c ∈ C.space) : ∃ c' ∈ C.space, selfDualMat π *ᵥ c' = c := by
  have : c ∈ C.space.map (Matrix.toLin' (selfDualMat π)) := by
    rw [show C.space.map (Matrix.toLin' (selfDualMat π)) = C.space from hP]; exact hc
  obtain ⟨u, hu, hu'⟩ := this
  exact ⟨u, hu, by simpa using hu'⟩

lemma inj_gen {C : StabilizerCode Q k} (L : LogicalBasis C) (π : Equiv.Perm Q)
    (hP : Preserves C (selfDualMat π)) (f : Fin k → Fin k ⊕ Fin k) (hf : Function.Injective f)
    (y : Fin k → ZMod 2)
    (h : ∀ b, ∑ j, y j * symp (selfDualMat π *ᵥ L.vec (f j)) (L.vec b) = 0) : ∀ j, y j = 0 := by
  set t : BVec Q := ∑ j, y j • L.vec (f j) with ht
  have htp : t ∈ sympPerp C.space :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (L.mem_perp _)
  have hMt : selfDualMat π *ᵥ t ∈ sympPerp C.space := by
    simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
    intro c hc
    obtain ⟨c', hc', rfl⟩ := sd_fwd π hP c hc
    show symp _ _ = 0
    rw [sd_symp]
    have := htp
    simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at this
    exact this c' hc'
  have hMt' : selfDualMat π *ᵥ t ∈ C.space := by
    apply KL L _ hMt
    intro b
    rw [ht, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, symp_sum_left, ]
    exact h b
  have htC : t ∈ C.space := sd_back π hP t hMt'
  intro j0
  have hz : symp t (L.vec (Sum.swap (f j0))) = 0 := by
    have := L.mem_perp (Sum.swap (f j0))
    simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at this
    exact this t htC
  rw [ht] at hz
  simp only [symp_sum_left, L.symp_vec, omega_swap] at hz
  simpa [hf.eq_iff] using hz

lemma block_unit {C : StabilizerCode Q k} (L : LogicalBasis C) (π : Equiv.Perm Q)
    (hP : Preserves C (selfDualMat π)) (f : Fin k → Fin k ⊕ Fin k) (hf : Function.Injective f)
    (B : Matrix (Fin k) (Fin k) (ZMod 2))
    (hB : ∀ i j, B i j = symp (selfDualMat π *ᵥ L.vec (f j)) (L.vec (f i)))
    (hz : ∀ i j, symp (selfDualMat π *ᵥ L.vec (f j)) (L.vec (Sum.swap (f i))) = 0)
    (hcov : ∀ b, ∃ i, b = f i ∨ b = Sum.swap (f i)) : IsUnit B.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a a' haa
  have h0 : B *ᵥ (a - a') = 0 := by rw [Matrix.mulVec_sub, haa, sub_self]
  have := inj_gen L π hP f hf (a - a') (by
    intro b
    obtain ⟨i, hi | hi⟩ := hcov b
    · subst hi
      have := congrFun h0 i
      simpa [Matrix.mulVec, dotProduct, hB, mul_comm] using this
    · subst hi
      simp [hz])
  funext j
  have := this j
  simpa [sub_eq_zero] using this

lemma xzero {C : StabilizerCode Q k} (L : LogicalBasis C) (hL : IsCSSBasis L) (π : Equiv.Perm Q)
    (j : Fin k) (p : Q) : (selfDualMat π *ᵥ L.vec (Sum.inl j)) (Sum.inl p) = 0 := by
  obtain ⟨i, rfl⟩ := π.surjective p
  rw [sd_inl]; exact congrFun (hL j).1 i

lemma zzero {C : StabilizerCode Q k} (L : LogicalBasis C) (hL : IsCSSBasis L) (π : Equiv.Perm Q)
    (j : Fin k) (p : Q) : (selfDualMat π *ᵥ L.vec (Sum.inr j)) (Sum.inr p) = 0 := by
  obtain ⟨i, rfl⟩ := π.surjective p
  rw [sd_inr]; exact congrFun (hL j).2 i

theorem main {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (π : Equiv.Perm Q) (hW : IsSelfDualityAut C π)
    (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L) :
    IsPureExchangeType (logicalMat L (selfDualMat π)) := by
  have hP : Preserves C.toStabilizerCode (selfDualMat π) := hW
  have hA : ∀ i j, symp (selfDualMat π *ᵥ L.vec (Sum.inl j)) (L.vec (Sum.inr i)) = 0 := by
    intro i j
    rw [symp_eq]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [xzero L hL π j p]
    have := (hL i).2
    have h2 : L.vec (Sum.inr i) (Sum.inl p) = 0 := congrFun this p
    rw [h2]; simp
  have hD : ∀ i j, symp (selfDualMat π *ᵥ L.vec (Sum.inr j)) (L.vec (Sum.inl i)) = 0 := by
    intro i j
    rw [symp_eq]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [zzero L hL π j p]
    have := (hL i).1
    have h2 : L.vec (Sum.inl i) (Sum.inr p) = 0 := congrFun this p
    rw [h2]; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine block_unit L π hP Sum.inl Sum.inl_injective _ (fun i j => rfl) hA ?_
    intro b; rcases b with i | i
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · refine block_unit L π hP Sum.inr Sum.inr_injective _ (fun i j => rfl) hD ?_
    intro b; rcases b with i | i
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl rfl⟩
  · ext i j; exact hA i j
  · ext i j; exact hD i j

end
end AutLimits

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : AutLimits.CSSCode Q k)
    (hC : AutLimits.IsPSD C) (π : Equiv.Perm Q) (hW : AutLimits.IsSelfDualityAut C π)
    (L : AutLimits.LogicalBasis C.toStabilizerCode) (hL : AutLimits.IsCSSBasis L) :
    AutLimits.IsPureExchangeType (AutLimits.logicalMat L (AutLimits.selfDualMat π)) :=
  AutLimits.main C π hW L hL
