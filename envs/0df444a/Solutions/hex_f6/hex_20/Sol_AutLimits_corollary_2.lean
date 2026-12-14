-- Prove2me | solution 1 for AutLimits.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:37:33.173217+00:00
-- url     : https://prove2.me/submissions/faae9d20-f37e-4c7a-8a49-068dcfc01fa2

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise
namespace AutLimits

lemma aut_apply_inl {Q : Type} [Fintype Q] [DecidableEq Q] (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (autMat π V *ᵥ u) (Sum.inl (π i)) =
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * u (Sum.inl i) +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * u (Sum.inr i) := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id]
  simp [ite_mul]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp), Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp

lemma aut_apply_inr {Q : Type} [Fintype Q] [DecidableEq Q] (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (autMat π V *ᵥ u) (Sum.inr (π i)) =
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * u (Sum.inl i) +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * u (Sum.inr i) := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id]
  simp [ite_mul]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp), Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp


lemma alg1 : ∀ a b c d ux uz x : ZMod 2, a * d + c * b = 1 → a * ux + c * uz = a * x →
    b * ux + d * uz = 0 → ux = a * d * x := by decide

lemma alg2 : ∀ a b c d ux uz z : ZMod 2, a * d + c * b = 1 → a * ux + c * uz = 0 →
    b * ux + d * uz = d * z → uz = a * d * z := by decide

lemma det_eq {Q : Type} (V : Q → GL (Fin 2) (ZMod 2)) (i : Q) :
    (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
      = 1 := by
  have h : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det (V i)).ne_zero
    simpa using this
  rw [Matrix.det_fin_two] at h
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = a at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = c at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = b at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = d at *
  revert a b c d
  decide

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma stab_x (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (x : Q → ZMod 2) (hx : x ∈ C.cx) :
    (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * x i) ∈ C.cx := by
  set M := autMat π V with hM
  set v : BVec Q := Sum.elim x (fun _ => 0) with hv
  have hvC : v ∈ C.space := by
    rw [C.space_eq]; exact ⟨hx, C.cz.zero_mem⟩
  have hMv : M *ᵥ v ∈ C.space := by
    have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hvC
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
    simpa using this
  set y : BVec Q := Sum.elim (fun j => (M *ᵥ v) (Sum.inl j)) (fun _ => 0) with hy
  have hyC : y ∈ C.space := by
    rw [C.space_eq] at hMv ⊢
    exact ⟨hMv.1, C.cz.zero_mem⟩
  have hyC' : y ∈ C.space.map (Matrix.toLin' M) := by rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hyC
  obtain ⟨u, huC, hu⟩ := hyC'
  have hu' : M *ᵥ u = y := by simpa using hu
  have huC2 := (C.space_eq u).1 huC
  convert huC2.1 using 1
  funext i
  have e1 := congrFun hu' (Sum.inl (π i))
  have e2 := congrFun hu' (Sum.inr (π i))
  simp only [hy, hv, Sum.elim_inl, Sum.elim_inr, hM, aut_apply_inl, aut_apply_inr] at e1 e2
  simp only [mul_zero, add_zero] at e1 e2
  exact (alg1 _ _ _ _ _ _ _ (det_eq V i) (by simpa [xPart] using e1) (by simpa [xPart, zPart] using e2)).symm

lemma stab_z (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (z : Q → ZMod 2) (hz : z ∈ C.cz) :
    (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * z i) ∈ C.cz := by
  set M := autMat π V with hM
  set v : BVec Q := Sum.elim (fun _ => 0) z with hv
  have hvC : v ∈ C.space := by
    rw [C.space_eq]; exact ⟨C.cx.zero_mem, hz⟩
  have hMv : M *ᵥ v ∈ C.space := by
    have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hvC
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
    simpa using this
  set y : BVec Q := Sum.elim (fun _ => 0) (fun j => (M *ᵥ v) (Sum.inr j)) with hy
  have hyC : y ∈ C.space := by
    rw [C.space_eq] at hMv ⊢
    exact ⟨C.cx.zero_mem, hMv.2⟩
  have hyC' : y ∈ C.space.map (Matrix.toLin' M) := by rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hyC
  obtain ⟨u, huC, hu⟩ := hyC'
  have hu' : M *ᵥ u = y := by simpa using hu
  have huC2 := (C.space_eq u).1 huC
  convert huC2.2 using 1
  funext i
  have e1 := congrFun hu' (Sum.inl (π i))
  have e2 := congrFun hu' (Sum.inr (π i))
  simp only [hy, hv, Sum.elim_inl, Sum.elim_inr, hM, aut_apply_inl, aut_apply_inr] at e1 e2
  simp only [mul_zero, zero_add] at e1 e2
  exact (alg2 _ _ _ _ _ _ _ (det_eq V i) (by simpa [xPart, zPart] using e1) (by simpa [xPart, zPart] using e2)).symm

theorem lemma2_main (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) :
    (∀ i, ¬ IsExchange1 (V i)) ∨ (∀ i, IsExchange1 (V i)) := by
  set w : Q → ZMod 2 := fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 with hw
  let R : (Q → ZMod 2) → BVec Q →ₗ[ZMod 2] BVec Q := fun t =>
    Matrix.toLin' (Matrix.diagonal fun p : Q ⊕ Q => t (Sum.elim id id p))
  have hR : ∀ t v p, R t v p = t (Sum.elim id id p) * v p := by
    intro t v p
    simp [R, Matrix.mulVec_diagonal]
  have hRw : ∀ v ∈ C.space, R w v ∈ C.space := by
    intro v hv
    rw [C.space_eq] at hv ⊢
    refine ⟨?_, ?_⟩
    · have := stab_x C π V hU _ hv.1
      convert this using 1
      funext i; simp [xPart, hR, hw]
    · have := stab_z C π V hU _ hv.2
      convert this using 1
      funext i; simp [zPart, hR, hw]
  have hsplit : ∀ v, R w v + R (fun i => 1 - w i) v = v := by
    intro v; funext p; simp [hR]; ring
  have hdec : ¬ ({i | w i = 1}.Nonempty ∧ ({i | w i = 1}ᶜ).Nonempty) := by
    intro ⟨hA, hB⟩
    apply hC
    refine ⟨{i | w i = 1}, hA, hB, C.space.map (R w), C.space.map (R fun i => 1 - w i), ?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩ i hi
      have hwi : w i = 0 := by
        have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
        exact this _ hi
      simp [hR, hwi]
    · rintro _ ⟨v, _, rfl⟩ i hi
      have hwi : w i = 1 := by simpa using hi
      simp [hR, hwi]
    · apply le_antisymm
      · intro v hv
        rw [← hsplit v]
        exact Submodule.mem_sup.2 ⟨R w v, ⟨v, hv, rfl⟩, R (fun i => 1 - w i) v,
          ⟨v, hv, rfl⟩, rfl⟩
      · refine sup_le ?_ ?_
        · rintro _ ⟨v, hv, rfl⟩; exact hRw v hv
        · rintro _ ⟨v, hv, rfl⟩
          have : R (fun i => 1 - w i) v = v - R w v := by
            rw [eq_sub_iff_add_eq, add_comm]; exact hsplit v
          rw [this]; exact C.space.sub_mem hv (hRw v hv)
  have key : ∀ (a d b c : ZMod 2), a * d + b * c = 1 →
      ((a * d = 1 → ¬ (c = 1 ∧ b = 1)) ∧ (a * d ≠ 1 → (c = 1 ∧ b = 1))) := by decide
  by_cases h1 : ∃ i, w i = 1
  · by_cases h2 : ∃ i, w i ≠ 1
    · exact absurd ⟨(let ⟨i, hi⟩ := h1; ⟨i, hi⟩), (let ⟨i, hi⟩ := h2; ⟨i, hi⟩)⟩ hdec
    · left
      push Not at h2
      intro i hex
      exact (key _ _ _ _ (det_eq V i)).1 (h2 i) hex
  · right
    push Not at h1
    intro i
    exact (key _ _ _ _ (det_eq V i)).2 (h1 i)

end

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma symp_eq (v w : BVec Q) :
    symp v w = ∑ i, (v (Sum.inl i) * w (Sum.inr i) + v (Sum.inr i) * w (Sum.inl i)) := by
  unfold symp sympForm omegaMat
  rw [Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [Matrix.one_apply, Finset.sum_add_distrib, mul_comm]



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


lemma algS : ∀ a b c d x z x' z' : ZMod 2, a * d + c * b = 1 →
    (a * x + c * z) * (b * x' + d * z') + (b * x + d * z) * (a * x' + c * z') = x * z' + z * x' := by
  decide

lemma aut_symp (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) (v w : BVec Q) :
    symp (autMat π V *ᵥ v) (autMat π V *ᵥ w) = symp v w := by
  rw [symp_eq, symp_eq]
  conv_lhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [aut_apply_inl, aut_apply_inr]
  exact algS _ _ _ _ _ _ _ _ (det_eq V q)

lemma pres_fwd {C : StabilizerCode Q k} {M : BMat Q} (h : Preserves C M) {v : BVec Q}
    (hv : v ∈ C.space) : M *ᵥ v ∈ C.space := by
  have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hv
  rw [show C.space.map (Matrix.toLin' M) = C.space from h] at this
  simpa using this

lemma pres_bwd {C : StabilizerCode Q k} {M : BMat Q} (h : Preserves C M) (c : BVec Q)
    (hc : c ∈ C.space) : ∃ c' ∈ C.space, M *ᵥ c' = c := by
  have : c ∈ C.space.map (Matrix.toLin' M) := by
    rw [show C.space.map (Matrix.toLin' M) = C.space from h]; exact hc
  obtain ⟨u, hu, hu'⟩ := this
  exact ⟨u, hu, by simpa using hu'⟩

lemma pres_perp {C : StabilizerCode Q k} {M : BMat Q}
    (hs : ∀ v w, symp (M *ᵥ v) (M *ᵥ w) = symp v w) (h : Preserves C M) {v : BVec Q}
    (hv : v ∈ sympPerp C.space) : M *ᵥ v ∈ sympPerp C.space := by
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢
  intro c hc
  obtain ⟨c', hc', rfl⟩ := pres_bwd h c hc
  show symp _ _ = 0
  rw [hs]; exact hv c' hc'

lemma projX_perp (C : CSSCode Q k) (u : BVec Q) (hu : u ∈ sympPerp C.space) :
    (Sum.elim (fun p => u (Sum.inl p)) (fun _ => 0) : BVec Q) ∈ sympPerp C.space := by
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at hu ⊢
  intro c hc
  have hc0 : (Sum.elim (fun _ => 0) (fun p => c (Sum.inr p)) : BVec Q) ∈ C.space := by
    rw [C.space_eq]
    have := ((C.space_eq c).1 hc).2
    exact ⟨C.cx.zero_mem, this⟩
  have h : symp _ u = 0 := hu _ hc0
  show symp _ _ = 0
  rw [symp_eq] at h ⊢
  simpa using h

lemma projZ_perp (C : CSSCode Q k) (u : BVec Q) (hu : u ∈ sympPerp C.space) :
    (Sum.elim (fun _ => 0) (fun p => u (Sum.inr p)) : BVec Q) ∈ sympPerp C.space := by
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at hu ⊢
  intro c hc
  have hc0 : (Sum.elim (fun p => c (Sum.inl p)) (fun _ => 0) : BVec Q) ∈ C.space := by
    rw [C.space_eq]
    have := ((C.space_eq c).1 hc).1
    exact ⟨this, C.cz.zero_mem⟩
  have h : symp _ u = 0 := hu _ hc0
  show symp _ _ = 0
  rw [symp_eq] at h ⊢
  simpa using h

lemma kl_x (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (x : Q → ZMod 2) (hp : (Sum.elim x (fun _ => 0) : BVec Q) ∈ sympPerp C.space)
    (h : ∀ j, symp (Sum.elim x (fun _ => 0) : BVec Q) (L.vec (Sum.inr j)) = 0) : x ∈ C.cx := by
  have hC : (Sum.elim x (fun _ => 0) : BVec Q) ∈ C.space := by
    refine KL L _ hp ?_
    intro b
    rcases b with j | j
    · rw [symp_eq]
      refine Finset.sum_eq_zero fun p _ => ?_
      have := congrFun (hL j).1 p
      simp only [zPart] at this
      simp [this]
    · exact h j
  have := ((C.space_eq _).1 hC).1
  exact this

lemma kl_z (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (z : Q → ZMod 2) (hp : (Sum.elim (fun _ => 0) z : BVec Q) ∈ sympPerp C.space)
    (h : ∀ j, symp (Sum.elim (fun _ => 0) z : BVec Q) (L.vec (Sum.inl j)) = 0) : z ∈ C.cz := by
  have hC : (Sum.elim (fun _ => 0) z : BVec Q) ∈ C.space := by
    refine KL L _ hp ?_
    intro b
    rcases b with j | j
    · exact h j
    · rw [symp_eq]
      refine Finset.sum_eq_zero fun p _ => ?_
      have := congrFun (hL j).2 p
      simp only [xPart] at this
      simp [this]
  have := ((C.space_eq _).1 hC).2
  exact this

lemma xmem_false (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (i : Fin k) (h : L.vec (Sum.inl i) ∈ C.space) : False := by
  have h1 := L.mem_perp (Sum.inr i)
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at h1
  have h2 : symp _ _ = 0 := h1 _ h
  rw [L.symp_vec] at h2
  simp [omegaMat, Matrix.fromBlocks] at h2

lemma zmem_false (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (i : Fin k) (h : L.vec (Sum.inr i) ∈ C.space) : False := by
  have h1 := L.mem_perp (Sum.inl i)
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff] at h1
  have h2 : symp _ _ = 0 := h1 _ h
  rw [L.symp_vec] at h2
  simp [omegaMat, Matrix.fromBlocks] at h2

lemma alg1' : ∀ a b c d x z t : ZMod 2, a * d + c * b = 1 → ¬ (b = 1 ∧ c = 1) →
    a * x + c * z = a * t + c * 0 → b * x + d * z = 0 → x = t := by decide

lemma alg2' : ∀ a b c d x z t : ZMod 2, a * d + c * b = 1 → ¬ (b = 1 ∧ c = 1) →
    a * x + c * z = 0 → b * x + d * z = b * 0 + d * t → z = t := by decide

lemma alg3 : ∀ a b c d x z t : ZMod 2, a * d + c * b = 1 → b = 1 → c = 1 →
    a * x + c * z = 0 → b * x + d * z = b * t + d * 0 → x = t := by decide

lemma c1_X (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (hne : ∀ q, ¬ IsExchange1 (V q))
    (i : Fin k) :
    ∃ j, symp (autMat π V *ᵥ L.vec (Sum.inl i)) (L.vec (Sum.inr j)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hu := pres_perp (aut_symp π V) hU (L.mem_perp (Sum.inl i))
  have hx : (fun p => (autMat π V *ᵥ L.vec (Sum.inl i)) (Sum.inl p)) ∈ C.cx := by
    refine kl_x C L hL _ (projX_perp C _ hu) ?_
    intro j
    rw [← hcon j, symp_eq, symp_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := congrFun (hL j).2 p
    simp only [xPart] at this
    simp [this]
  have hmem : (Sum.elim (fun p => (autMat π V *ᵥ L.vec (Sum.inl i)) (Sum.inl p)) (fun _ => 0) :
      BVec Q) ∈ C.space := by
    rw [C.space_eq]; exact ⟨hx, C.cz.zero_mem⟩
  obtain ⟨c', hc', hMc'⟩ := pres_bwd hU _ hmem
  obtain ⟨hcx, hcz⟩ := (C.space_eq c').1 hc'
  refine xmem_false C L hL i ?_
  rw [C.space_eq]
  refine ⟨?_, ?_⟩
  · convert hcx using 1
    funext q
    have e1 := congrFun hMc' (Sum.inl (π q))
    have e2 := congrFun hMc' (Sum.inr (π q))
    have hz : L.vec (Sum.inl i) (Sum.inr q) = 0 := congrFun (hL i).1 q
    simp only [aut_apply_inl, aut_apply_inr, Sum.elim_inl, Sum.elim_inr, hz] at e1 e2
    exact (alg1' _ _ _ _ _ _ _ (det_eq V q) (hne q) (by simpa [xPart, zPart] using e1)
      (by simpa [xPart, zPart] using e2)).symm
  · rw [(hL i).1]; exact C.cz.zero_mem

lemma c1_Z (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (hne : ∀ q, ¬ IsExchange1 (V q))
    (i : Fin k) :
    ∃ j, symp (autMat π V *ᵥ L.vec (Sum.inr i)) (L.vec (Sum.inl j)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hu := pres_perp (aut_symp π V) hU (L.mem_perp (Sum.inr i))
  have hx : (fun p => (autMat π V *ᵥ L.vec (Sum.inr i)) (Sum.inr p)) ∈ C.cz := by
    refine kl_z C L hL _ (projZ_perp C _ hu) ?_
    intro j
    rw [← hcon j, symp_eq, symp_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := congrFun (hL j).1 p
    simp only [zPart] at this
    simp [this]
  have hmem : (Sum.elim (fun _ => 0) (fun p => (autMat π V *ᵥ L.vec (Sum.inr i)) (Sum.inr p)) :
      BVec Q) ∈ C.space := by
    rw [C.space_eq]; exact ⟨C.cx.zero_mem, hx⟩
  obtain ⟨c', hc', hMc'⟩ := pres_bwd hU _ hmem
  obtain ⟨hcx, hcz⟩ := (C.space_eq c').1 hc'
  refine zmem_false C L hL i ?_
  rw [C.space_eq]
  refine ⟨?_, ?_⟩
  · rw [(hL i).2]; exact C.cx.zero_mem
  · convert hcz using 1
    funext q
    have e1 := congrFun hMc' (Sum.inl (π q))
    have e2 := congrFun hMc' (Sum.inr (π q))
    have hz : L.vec (Sum.inr i) (Sum.inl q) = 0 := congrFun (hL i).2 q
    simp only [aut_apply_inl, aut_apply_inr, Sum.elim_inl, Sum.elim_inr, hz] at e1 e2
    exact (alg2' _ _ _ _ _ _ _ (det_eq V q) (hne q) (by simpa [xPart, zPart] using e1)
      (by simpa [xPart, zPart] using e2)).symm

lemma c2_X (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (hex : ∀ q, IsExchange1 (V q))
    (i : Fin k) :
    ∃ j, symp (autMat π V *ᵥ L.vec (Sum.inl i)) (L.vec (Sum.inl j)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hu := pres_perp (aut_symp π V) hU (L.mem_perp (Sum.inl i))
  have hx : (fun p => (autMat π V *ᵥ L.vec (Sum.inl i)) (Sum.inr p)) ∈ C.cz := by
    refine kl_z C L hL _ (projZ_perp C _ hu) ?_
    intro j
    rw [← hcon j, symp_eq, symp_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := congrFun (hL j).1 p
    simp only [zPart] at this
    simp [this]
  have hmem : (Sum.elim (fun _ => 0) (fun p => (autMat π V *ᵥ L.vec (Sum.inl i)) (Sum.inr p)) :
      BVec Q) ∈ C.space := by
    rw [C.space_eq]; exact ⟨C.cx.zero_mem, hx⟩
  obtain ⟨c', hc', hMc'⟩ := pres_bwd hU _ hmem
  obtain ⟨hcx, hcz⟩ := (C.space_eq c').1 hc'
  refine xmem_false C L hL i ?_
  rw [C.space_eq]
  refine ⟨?_, ?_⟩
  · convert hcx using 1
    funext q
    have e1 := congrFun hMc' (Sum.inl (π q))
    have e2 := congrFun hMc' (Sum.inr (π q))
    have hz : L.vec (Sum.inl i) (Sum.inr q) = 0 := congrFun (hL i).1 q
    simp only [aut_apply_inl, aut_apply_inr, Sum.elim_inl, Sum.elim_inr, hz] at e1 e2
    obtain ⟨hb, hc⟩ := hex q
    exact (alg3 _ _ _ _ _ _ _ (det_eq V q) hb hc (by simpa [xPart, zPart] using e1)
      (by simpa [xPart, zPart] using e2)).symm
  · rw [(hL i).1]; exact C.cz.zero_mem

lemma loc_xx (c : Fin k → Matrix (Fin 2) (Fin 2) (ZMod 2)) (j i : Fin k) :
    localMat c (Sum.inl j) (Sum.inl i) = if j = i then c i 0 0 else 0 := by
  simp [localMat, qubitOf, bitType]
  split_ifs with h <;> simp_all

lemma loc_zz (c : Fin k → Matrix (Fin 2) (Fin 2) (ZMod 2)) (j i : Fin k) :
    localMat c (Sum.inr j) (Sum.inr i) = if j = i then c i 1 1 else 0 := by
  simp [localMat, qubitOf, bitType]
  split_ifs with h <;> simp_all

lemma loc_zx (c : Fin k → Matrix (Fin 2) (Fin 2) (ZMod 2)) (j i : Fin k) :
    localMat c (Sum.inr j) (Sum.inl i) = if j = i then c i 1 0 else 0 := by
  simp [localMat, qubitOf, bitType]
  split_ifs with h <;> simp_all

theorem main {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (L : LogicalBasis C.toStabilizerCode)
    (hL : IsCSSBasis L) (J : Finset (Fin k)) (hJ : J.Nonempty) (hJk : J ≠ Finset.univ)
    (c : Fin k → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hcJ : ∀ i ∈ J, c i = cH ∨ c i = cSH ∨ c i = cHS) (hcI : ∀ i ∉ J, c i = cI) :
    ¬ ∃ (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)),
      Preserves C.toStabilizerCode (autMat π V) ∧ logicalMat L (autMat π V) = localMat c := by
  rintro ⟨π, V, hU, hlog⟩
  have hentry : ∀ a b, symp (autMat π V *ᵥ L.vec b) (L.vec (Sum.swap a)) = localMat c a b := by
    intro a b; rw [← hlog]; rfl
  rcases lemma2_main C hC π V hU with hne | hex
  · obtain ⟨i, hi⟩ := hJ
    rcases hcJ i hi with h | h | h
    · obtain ⟨j, hj⟩ := c1_X C L hL π V hU hne i
      apply hj
      have := hentry (Sum.inl j) (Sum.inl i)
      rw [loc_xx] at this
      simp only [Sum.swap_inl] at this
      rw [this]; split_ifs with hji
      · subst hji; rw [h]; rfl
      · rfl
    · obtain ⟨j, hj⟩ := c1_X C L hL π V hU hne i
      apply hj
      have := hentry (Sum.inl j) (Sum.inl i)
      rw [loc_xx] at this
      simp only [Sum.swap_inl] at this
      rw [this]; split_ifs with hji
      · subst hji; rw [h]; rfl
      · rfl
    · obtain ⟨j, hj⟩ := c1_Z C L hL π V hU hne i
      apply hj
      have := hentry (Sum.inr j) (Sum.inr i)
      rw [loc_zz] at this
      simp only [Sum.swap_inr] at this
      rw [this]; split_ifs with hji
      · subst hji; rw [h]; rfl
      · rfl
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra hall
      push Not at hall
      exact hJk (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨j, hj⟩ := c2_X C L hL π V hU hex i
    apply hj
    have := hentry (Sum.inr j) (Sum.inl i)
    rw [loc_zx] at this
    simp only [Sum.swap_inr] at this
    rw [this]; split_ifs with hji
    · subst hji; rw [hcI _ hi]; rfl
    · rfl

end
end AutLimits

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : AutLimits.CSSCode Q k)
    (hC : ¬ AutLimits.IsDecomposable C.toStabilizerCode) (L : AutLimits.LogicalBasis C.toStabilizerCode)
    (hL : AutLimits.IsCSSBasis L) (J : Finset (Fin k)) (hJ : J.Nonempty) (hJk : J ≠ Finset.univ)
    (c : Fin k → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hcJ : ∀ i ∈ J, c i = AutLimits.cH ∨ c i = AutLimits.cSH ∨ c i = AutLimits.cHS)
    (hcI : ∀ i ∉ J, c i = AutLimits.cI) :
    ¬ ∃ (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)),
      AutLimits.Preserves C.toStabilizerCode (AutLimits.autMat π V) ∧
        AutLimits.logicalMat L (AutLimits.autMat π V) = AutLimits.localMat c :=
  AutLimits.main C hC L hL J hJ hJk c hcJ hcI
