-- Prove2me | solution 1 for FoxmanQFT.eq_3_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T13:04:54.555836+00:00
-- url     : https://prove2.me/submissions/017d7ba0-965e-47cf-94bc-bb05e99b32bd

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open SemisimpleQFT

open scoped BigOperators ComplexConjugate

namespace P2M_d21de4d6

variable {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J] [DecidableEq J]

open scoped Classical in
lemma sum_Idx {M : Type*} [AddCommMonoid M] (F : FourierData A Λ J) (g : J → J → M) :
    ∑ p : F.Idx, g p.row p.col = ∑ i, ∑ j, if F.lab i = F.lab j then g i j else 0 := by
  rw [← Fintype.sum_prod_type' (fun i j => if F.lab i = F.lab j then g i j else 0)]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun q : J × J => g q.1 q.2)).symm

lemma rep_EI (F : FourierData A Λ J) (p : F.Idx) :
    F.rep (F.EI p) = Matrix.single p.row p.col (1 : ℂ) :=
  F.rep_E (i := p.row) (j := p.col) p.2

/-- coordinates in the Fourier basis -/
noncomputable def coordEquiv (F : FourierData A Λ J) : A ≃ₗ[ℂ] (F.Idx → ℂ) where
  toFun x := fun p => F.rep x p.row p.col
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp
  invFun c := ∑ p, c p • F.EI p
  left_inv x := by
    classical
    apply F.rep_injective
    simp only [map_sum, map_smul, rep_EI]
    rw [sum_Idx F (fun i j => F.rep x i j • Matrix.single i j (1 : ℂ))]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (F.rep x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [F.rep_block x i j h, Matrix.single_zero]
  right_inv c := by
    funext p
    simp only [map_sum, map_smul, rep_EI, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨h1, h2⟩
      exact hqp (Subtype.ext (Prod.ext h1 h2))
    · intro h; exact absurd (Finset.mem_univ p) h

noncomputable def fbasis (F : FourierData A Λ J) : Module.Basis F.Idx ℂ A :=
  Module.Basis.ofEquivFun (coordEquiv F)

lemma fbasis_repr (F : FourierData A Λ J) (x : A) (p : F.Idx) :
    (fbasis F).repr x p = F.rep x p.row p.col := rfl

lemma fbasis_apply (F : FourierData A Λ J) (p : F.Idx) : fbasis F p = F.EI p := by
  rw [fbasis, Module.Basis.coe_ofEquivFun]
  simp [coordEquiv, Pi.single_apply]

lemma regTrace_eq_Idx (F : FourierData A Λ J) (z : A) :
    regTrace A z = ∑ p : F.Idx, F.rep z p.row p.row := by
  unfold regTrace
  rw [LinearMap.trace_eq_matrix_trace ℂ (fbasis F)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, fbasis_repr,
    LinearMap.mulLeft_apply, map_mul, fbasis_apply, rep_EI]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_single_apply_same, mul_one]

lemma regTrace_eq (F : FourierData A Λ J) (z : A) :
    regTrace A z = ∑ m : J, (F.dim (F.lab m) : ℂ) * F.rep z m m := by
  classical
  rw [regTrace_eq_Idx F z, sum_Idx F (fun i _ => F.rep z i i)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [FourierData.dim, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext j
  simp [eq_comm]

lemma dim_pos (F : FourierData A Λ J) (m : J) : 0 < F.dim (F.lab m) := by
  have : Nonempty {i : J // F.lab i = F.lab m} := ⟨⟨m, rfl⟩⟩
  exact Nat.card_pos (α := {i : J // F.lab i = F.lab m})

lemma regTrace_mul_E (F : FourierData A Λ J) {i j : J} (h : F.lab i = F.lab j) (y : A) :
    regTrace A (y * F.E i j) = (F.dim (F.lab i) : ℂ) * F.rep y j i := by
  rw [regTrace_eq F, map_mul, F.rep_E h, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, h]
  · intro m _ hmj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hmj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma E_mul_E (F : FourierData A Λ J) {i j k : J} (h1 : F.lab i = F.lab j)
    (h2 : F.lab j = F.lab k) : F.E i j * F.E j k = F.E i k := by
  apply F.rep_injective
  rw [map_mul, F.rep_E h1, F.rep_E h2, F.rep_E (h1.trans h2), Matrix.single_mul_single_same,
    mul_one]

section Group

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

lemma regTrace_group (z : MonoidAlgebra ℂ G) :
    regTrace (MonoidAlgebra ℂ G) z = (Fintype.card G : ℂ) * z.coeff 1 := by
  unfold regTrace
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  change ∑ i, (z * MonoidAlgebra.single i 1).coeff i = _
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_inv_cancel, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma coeff_E (F : FourierData (MonoidAlgebra ℂ G) Λ J) {i j : J} (h : F.lab i = F.lab j)
    (g : G) :
    (F.E i j).coeff g =
      (F.dim (F.lab i) : ℂ) * F.rep (MonoidAlgebra.of ℂ G g⁻¹) j i / Fintype.card G := by
  have h1 := regTrace_mul_E F h (MonoidAlgebra.of ℂ G g⁻¹)
  rw [regTrace_group, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, inv_inv,
    mul_one, one_mul] at h1
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff hG, mul_comm, h1, MonoidAlgebra.of_apply]

omit [Fintype G] [DecidableEq G] in
lemma rep_inv (F : FourierData (MonoidAlgebra ℂ G) Λ J)
    (hU : ∀ g : G, F.rep (MonoidAlgebra.of ℂ G g) ∈ Matrix.unitaryGroup J ℂ) (g : G) :
    F.rep (MonoidAlgebra.of ℂ G g⁻¹) = star (F.rep (MonoidAlgebra.of ℂ G g)) := by
  have h1 : F.rep (MonoidAlgebra.of ℂ G g⁻¹) * F.rep (MonoidAlgebra.of ℂ G g) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have h2 : F.rep (MonoidAlgebra.of ℂ G g) * star (F.rep (MonoidAlgebra.of ℂ G g)) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (hU g)
  calc F.rep (MonoidAlgebra.of ℂ G g⁻¹)
      = F.rep (MonoidAlgebra.of ℂ G g⁻¹) *
          (F.rep (MonoidAlgebra.of ℂ G g) * star (F.rep (MonoidAlgebra.of ℂ G g))) := by
        rw [h2, mul_one]
    _ = star (F.rep (MonoidAlgebra.of ℂ G g)) := by rw [← mul_assoc, h1, one_mul]

lemma coeff_E' (F : FourierData (MonoidAlgebra ℂ G) Λ J)
    (hU : ∀ g : G, F.rep (MonoidAlgebra.of ℂ G g) ∈ Matrix.unitaryGroup J ℂ)
    {i j : J} (h : F.lab i = F.lab j) (g : G) :
    (F.E i j).coeff g =
      (F.dim (F.lab i) : ℂ) * conj (F.rep (MonoidAlgebra.of ℂ G g) i j) / Fintype.card G := by
  rw [coeff_E F h, rep_inv F hU, Matrix.star_apply]
  rfl

lemma conj_coeff_E (F : FourierData (MonoidAlgebra ℂ G) Λ J)
    (hU : ∀ g : G, F.rep (MonoidAlgebra.of ℂ G g) ∈ Matrix.unitaryGroup J ℂ)
    {i j : J} (h : F.lab i = F.lab j) (g : G) :
    conj ((F.E i j).coeff g) =
      (F.dim (F.lab i) : ℂ) * F.rep (MonoidAlgebra.of ℂ G g) i j / Fintype.card G := by
  rw [coeff_E' F hU h]
  simp [map_div₀, map_mul]

lemma sum_norm_sq (F : FourierData (MonoidAlgebra ℂ G) Λ J)
    (hU : ∀ g : G, F.rep (MonoidAlgebra.of ℂ G g) ∈ Matrix.unitaryGroup J ℂ)
    {i j : J} (h : F.lab i = F.lab j) :
    (∑ g : G, ‖(F.E i j).coeff g‖ ^ 2 : ℝ) = F.dim (F.lab i) / Fintype.card G := by
  have key : ∀ g : G, (((‖(F.E i j).coeff g‖ ^ 2 : ℝ)) : ℂ) =
      (F.E i j).coeff g * (F.E j i).coeff g⁻¹ := by
    intro g
    have : (F.E j i).coeff g⁻¹ = conj ((F.E i j).coeff g) := by
      rw [coeff_E F h.symm, conj_coeff_E F hU h, inv_inv, h]
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum : ∑ g : G, (F.E i j).coeff g * (F.E j i).coeff g⁻¹ = (F.E i i).coeff 1 := by
    rw [← E_mul_E F h h.symm, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
    · simp only [mul_one]
    all_goals (try (intro g; simp))
  have hii : (F.E i i).coeff 1 = F.dim (F.lab i) / Fintype.card G := by
    rw [coeff_E F rfl]
    simp only [inv_one, map_one, Matrix.one_apply_eq, mul_one]
  apply Complex.ofReal_injective
  push_cast
  rw [← hii, ← hsum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← key g]
  push_cast
  ring

end Group

end P2M_d21de4d6

theorem solution {G : Type} [Group G] [Fintype G] [DecidableEq G] {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (MonoidAlgebra ℂ G) Λ J)
    (hU : ∀ g : G, F.rep (MonoidAlgebra.of ℂ G g) ∈ Matrix.unitaryGroup J ℂ) :
    ∀ p : F.Idx,
      (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).norm (F.EI p) ^ 2 =
          (F.dim (F.lab p.row) : ℝ) / Fintype.card G ∧
      ∀ g : G,
        F.FT (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)) p g =
          ((Real.sqrt ((F.dim (F.lab p.row) : ℝ) / Fintype.card G) : ℝ) : ℂ) *
            F.rep (MonoidAlgebra.of ℂ G g) p.row p.col := by
  intro p
  have hcoord : ∀ x : MonoidAlgebra ℂ G, ∀ g,
      (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).coord x g = x.coeff g := fun x g => rfl
  have hsum : ∑ g : G, ‖(F.EI p).coeff g‖ ^ 2 = (F.dim (F.lab p.row) : ℝ) / Fintype.card G :=
    P2M_d21de4d6.sum_norm_sq F hU p.2
  have hnorm : (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).norm (F.EI p) =
      Real.sqrt ((F.dim (F.lab p.row) : ℝ) / Fintype.card G) := by
    unfold CompBasis.norm
    simp only [hcoord]
    rw [← hsum]
  have hpos : 0 < (F.dim (F.lab p.row) : ℝ) / Fintype.card G := by
    apply div_pos
    · exact_mod_cast P2M_d21de4d6.dim_pos F p.row
    · exact_mod_cast Fintype.card_pos
  refine ⟨?_, fun g => ?_⟩
  · rw [hnorm, Real.sq_sqrt hpos.le]
  · have hinner : (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).inner (F.EI p)
        ((CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).vec g) = conj ((F.EI p).coeff g) := by
      unfold CompBasis.inner
      simp only [hcoord]
      change ∑ x, _ * (MonoidAlgebra.single g (1:ℂ)).coeff x = _
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hFT : F.FT (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)) p g =
        (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).inner (F.EI p)
          ((CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).vec g) /
          ((CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).norm (F.EI p) : ℂ) := rfl
    have hc : conj ((F.EI p).coeff g) =
        (F.dim (F.lab p.row) : ℂ) * F.rep (MonoidAlgebra.of ℂ G g) p.row p.col /
          Fintype.card G :=
      P2M_d21de4d6.conj_coeff_E F hU (i := p.row) (j := p.col) p.2 g
    rw [hFT, hinner, hnorm, hc]
    set s := Real.sqrt ((F.dim (F.lab p.row) : ℝ) / Fintype.card G) with hs_def
    have hs : s * s = (F.dim (F.lab p.row) : ℝ) / Fintype.card G := Real.mul_self_sqrt hpos.le
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hsC : (F.dim (F.lab p.row) : ℂ) / Fintype.card G = (s : ℂ) * s := by
      rw [← Complex.ofReal_mul, hs]
      push_cast
      rfl
    rw [eq_comm, eq_div_iff hs0, mul_div_right_comm, hsC]
    ring
