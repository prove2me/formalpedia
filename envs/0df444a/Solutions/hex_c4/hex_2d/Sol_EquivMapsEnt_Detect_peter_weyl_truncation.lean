-- Prove2me | solution 1 for EquivMapsEnt.Detect.peter_weyl_truncation
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:51:04.631476+00:00
-- url     : https://prove2.me/submissions/e309dece-565f-4313-a30f-2103bce8ec31

import Definitions.hex_b7.hex_f7.Def_EquivMapsEnt_Detect_Lift

open EquivMapsEnt.Detect

open MeasureTheory
open scoped Matrix ComplexOrder

namespace P2M_c42dae66

noncomputable section

instance matrixPMS (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))

lemma isCompact_unitary (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hcl : IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isClosed_unitary
  have hsub : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
        (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_bound_of_unitary hU i j
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _) hcl hsub

instance unitaryCompact (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitary n)

instance unitaryPMS (n : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  Topology.IsInducing.subtypeVal.pseudoMetrizableSpace

/-- The group `U(n)` as a type. -/
abbrev UG (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- The coordinate function `U ↦ U i j`. -/
def coord (n : ℕ) (i j : Fin n) : C(UG n, ℂ) :=
  ⟨fun U => (U : Matrix (Fin n) (Fin n) ℂ) i j, continuous_subtype_val.matrix_elem i j⟩

/-- The generators: `1`, the coordinates and their conjugates. -/
def gens (n : ℕ) : Set C(UG n, ℂ) :=
  insert 1 (Set.range (fun p : Fin n × Fin n => coord n p.1 p.2) ∪
    Set.range (fun p : Fin n × Fin n => star (coord n p.1 p.2)))

/-- Polynomials of degree `≤ 1` in the entries and their conjugates. -/
def Vsp (n : ℕ) : Submodule ℂ C(UG n, ℂ) := Submodule.span ℂ (gens n)

lemma one_le_V (n : ℕ) : 1 ≤ Vsp n :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

lemma V_fg (n : ℕ) : (Vsp n).FG := by
  apply Submodule.fg_span
  exact ((Set.finite_range _).union (Set.finite_range _)).insert 1

lemma pow_mono (n : ℕ) : Monotone (fun d : ℕ => Vsp n ^ d) := by
  apply monotone_nat_of_le_succ
  intro a
  show Vsp n ^ a ≤ Vsp n ^ (a + 1)
  rw [Submodule.pow_succ]
  calc Vsp n ^ a = Vsp n ^ a * 1 := (Submodule.mul_one _).symm
    _ ≤ Vsp n ^ a * Vsp n := mul_le_mul' le_rfl (one_le_V n)

/-- Left translation by `W⁻¹`. -/
def mulL {n : ℕ} (W : UG n) : C(UG n, UG n) := ⟨fun U => W⁻¹ * U, continuous_const_mul _⟩

/-- The translation action on continuous functions. -/
noncomputable def transl {n : ℕ} (W : UG n) : C(UG n, ℂ) →⋆ₐ[ℂ] C(UG n, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ (mulL W)

lemma transl_apply {n : ℕ} (W : UG n) (f : C(UG n, ℂ)) (U : UG n) :
    transl W f U = f (W⁻¹ * U) := rfl

lemma transl_coord {n : ℕ} (W : UG n) (i j : Fin n) :
    transl W (coord n i j) =
      ∑ k, ((W⁻¹ : UG n) : Matrix (Fin n) (Fin n) ℂ) i k • coord n k j := by
  ext U
  simp [transl_apply, coord, Matrix.mul_apply]

lemma transl_V {n : ℕ} (W : UG n) :
    (Vsp n).map (transl W).toAlgHom.toLinearMap ≤ Vsp n := by
  rw [Vsp, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have hcoord : ∀ i j, transl W (coord n i j) ∈ Submodule.span ℂ (gens n) := by
    intro i j
    rw [transl_coord]
    refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact Set.mem_insert_of_mem _ (Or.inl ⟨(k, j), rfl⟩)
  rcases hf with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [AlgHom.toLinearMap_apply, map_one]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · exact hcoord p.1 p.2
  · simp only [AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_star]
    rw [transl_coord, star_sum]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    rw [star_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Or.inr ⟨(k, p.2), rfl⟩)))

lemma transl_pow {n : ℕ} (W : UG n) (d : ℕ) :
    (Vsp n ^ d).map (transl W).toAlgHom.toLinearMap ≤ Vsp n ^ d := by
  rw [Submodule.map_pow]
  exact pow_le_pow_left' (transl_V W) d

/-- The union of the `V ^ d` is dense (Stone–Weierstrass). -/
lemma dense_V (n : ℕ) : Dense (⋃ d, ((Vsp n ^ d : Submodule ℂ C(UG n, ℂ)) : Set C(UG n, ℂ))) := by
  set s : Set C(UG n, ℂ) := Set.range (fun p : Fin n × Fin n => coord n p.1 p.2) with hs
  let A : StarSubalgebra ℂ C(UG n, ℂ) := StarAlgebra.adjoin ℂ s
  have hsep : A.SeparatesPoints := by
    intro U U' hne
    have : ∃ i j, (U : Matrix (Fin n) (Fin n) ℂ) i j ≠ (U' : Matrix (Fin n) (Fin n) ℂ) i j := by
      by_contra h
      push Not at h
      exact hne (Subtype.ext (Matrix.ext h))
    obtain ⟨i, j, hij⟩ := this
    refine ⟨coord n i j, ⟨coord n i j, ?_, rfl⟩, hij⟩
    exact StarAlgebra.subset_adjoin ℂ s ⟨(i, j), rfl⟩
  have hA : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hsub : (A : Set C(UG n, ℂ)) ⊆
      ⋃ d, ((Vsp n ^ d : Submodule ℂ C(UG n, ℂ)) : Set C(UG n, ℂ)) := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin ℂ (s ∪ star s) := by
      rw [← StarAlgebra.adjoin_toSubalgebra]
      exact hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem y hy =>
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      rw [pow_one]
      apply Submodule.subset_span
      rcases hy with ⟨p, rfl⟩ | hy
      · exact Set.mem_insert_of_mem _ (Or.inl ⟨p, rfl⟩)
      · rw [Set.mem_star] at hy
        obtain ⟨p, hp⟩ := hy
        have : y = star (coord n p.1 p.2) := by
          simp only at hp
          rw [hp, star_star]
        rw [this]
        exact Set.mem_insert_of_mem _ (Or.inr ⟨p, rfl⟩)
    | algebraMap r =>
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rw [pow_zero]
      exact Submodule.algebraMap_mem r
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hz
      refine Set.mem_iUnion.mpr ⟨a + b, ?_⟩
      exact Submodule.add_mem _ (pow_mono n (Nat.le_add_right a b) ha)
        (pow_mono n (Nat.le_add_left b a) hb)
    | mul y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hz
      refine Set.mem_iUnion.mpr ⟨a + b, ?_⟩
      rw [pow_add]
      exact Submodule.mul_mem_mul ha hb
  have hcl : closure (A : Set C(UG n, ℂ)) = Set.univ := by
    rw [← StarSubalgebra.topologicalClosure_coe, hA]
    rfl
  exact Dense.mono hsub (dense_iff_closure_eq.mpr hcl)

variable {n N : ℕ} (μ : Measure (UG n)) [IsProbabilityMeasure μ]

/-- `f ↦ f · e_i` followed by the inclusion into `L²`. -/
noncomputable def Φ (N : ℕ) (i : Fin N) : C(UG n, ℂ) →L[ℂ] LiftSpace n N μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).compLeftContinuous
      ℂ (UG n))

/-- The exhaustion. -/
noncomputable def Kd (N d : ℕ) : Submodule ℂ (LiftSpace n N μ) :=
  ⨆ i : Fin N, (Vsp n ^ d).map (Φ μ N i : C(UG n, ℂ) →ₗ[ℂ] LiftSpace n N μ)

lemma Kd_mono (N : ℕ) : Monotone (Kd μ N) := by
  intro a b h
  apply iSup_mono
  intro i
  exact Submodule.map_mono (pow_mono n h)

lemma Kd_fin (N d : ℕ) : FiniteDimensional ℂ (Kd μ N d) := by
  apply Module.Finite.iff_fg.mpr
  apply Submodule.fg_iSup
  intro i
  exact Submodule.FG.map _ (Submodule.FG.pow (V_fg n) d)

lemma regRep_Φ [μ.IsHaarMeasure] (W : UG n) (i : Fin N) (f : C(UG n, ℂ)) :
    regRep μ W (Φ μ N i f) = Φ μ N i (transl W f) := by
  have hT : MeasurePreserving (fun U : UG n => W⁻¹ * U) μ μ :=
    ⟨(continuous_const_mul (W⁻¹)).measurable, map_mul_left_eq_self μ W⁻¹⟩
  set g : C(UG n, EuclideanSpace ℂ (Fin N)) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).compLeftContinuous
      ℂ (UG n) f with hg
  set g' : C(UG n, EuclideanSpace ℂ (Fin N)) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).compLeftContinuous
      ℂ (UG n) (transl W f) with hg'
  have hΦf : Φ μ N i f = ContinuousMap.toLp 2 μ ℂ g := rfl
  have hΦTf : Φ μ N i (transl W f) = ContinuousMap.toLp 2 μ ℂ g' := rfl
  have hreg : regRep μ W (Φ μ N i f) =
      Lp.compMeasurePreserving (fun U => W⁻¹ * U) hT (Φ μ N i f) := rfl
  rw [hreg, hΦTf]
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (Φ μ N i f) hT
  have h2 : (Φ μ N i f : UG n → EuclideanSpace ℂ (Fin N)) =ᵐ[μ] g := by
    rw [hΦf]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g'
  have h4 : (⇑(Φ μ N i f)) ∘ (fun U => W⁻¹ * U) =ᵐ[μ] ⇑g ∘ (fun U => W⁻¹ * U) :=
    hT.quasiMeasurePreserving.ae_eq_comp h2
  have h5 : (⇑g ∘ fun U => W⁻¹ * U) = ⇑g' := by
    funext U
    rfl
  rw [h5] at h4
  exact h1.trans (h4.trans h3.symm)

lemma Kd_inv [μ.IsHaarMeasure] (N d : ℕ) (W : UG n) (ψ : LiftSpace n N μ) (hψ : ψ ∈ Kd μ N d) :
    regRep μ W ψ ∈ Kd μ N d := by
  refine Submodule.iSup_induction _ (motive := fun ψ => regRep μ W ψ ∈ Kd μ N d) hψ ?_ ?_ ?_
  · intro i x hx
    obtain ⟨f, hf, rfl⟩ := hx
    have : regRep μ W ((Φ μ N i : C(UG n, ℂ) →ₗ[ℂ] LiftSpace n N μ) f) =
        (Φ μ N i : C(UG n, ℂ) →ₗ[ℂ] LiftSpace n N μ) (transl W f) := regRep_Φ μ W i f
    rw [this]
    apply (le_iSup (fun i : Fin N => (Vsp n ^ d).map
      (Φ μ N i : C(UG n, ℂ) →ₗ[ℂ] LiftSpace n N μ)) i)
    exact ⟨transl W f, transl_pow W d ⟨f, hf, rfl⟩, rfl⟩
  · simp
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

lemma decomp (g : C(UG n, EuclideanSpace ℂ (Fin N))) :
    g = ∑ i : Fin N, (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))).compLeftContinuous ℂ (UG n)
        ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ).compLeftContinuous ℂ (UG n) g) := by
  ext1 x
  have := (EuclideanSpace.basisFun (Fin N) ℂ).sum_repr (g x)
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at this
  rw [ContinuousMap.sum_apply]
  simp only [ContinuousLinearMap.compLeftContinuous_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.coe_proj]
  exact this.symm

lemma Kd_dense (N : ℕ) : Dense (⋃ d, (Kd μ N d : Set (LiftSpace n N μ))) := by
  rw [← Submodule.coe_iSup_of_directed (Kd μ N) (Kd_mono μ N).directed_le]
  set D : Submodule ℂ (LiftSpace n N μ) := ⨆ d, Kd μ N d with hD
  have hΦ : ∀ i (f : C(UG n, ℂ)), Φ μ N i f ∈ D.topologicalClosure := by
    intro i f
    have hf : f ∈ closure (⋃ d, ((Vsp n ^ d : Submodule ℂ C(UG n, ℂ)) : Set C(UG n, ℂ))) := by
      rw [(dense_V n).closure_eq]
      exact Set.mem_univ f
    have h1 := image_closure_subset_closure_image (Φ μ N i).continuous ⟨f, hf, rfl⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ h1
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hg
    have : (Φ μ N i g) ∈ Kd μ N d := by
      apply (le_iSup (fun i : Fin N => (Vsp n ^ d).map
        (Φ μ N i : C(UG n, ℂ) →ₗ[ℂ] LiftSpace n N μ)) i)
      exact ⟨g, hd, rfl⟩
    exact (le_iSup (Kd μ N) d) this
  have hrange : ∀ g : C(UG n, EuclideanSpace ℂ (Fin N)),
      ContinuousMap.toLp 2 μ ℂ g ∈ D.topologicalClosure := by
    intro g
    rw [decomp g, map_sum]
    exact Submodule.sum_mem _ (fun i _ => hΦ i _)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro ψ _
  have hdr := ContinuousMap.toLp_denseRange (E := EuclideanSpace ℂ (Fin N)) (μ := μ) ℂ (p := 2)
    (by simp)
  have : ψ ∈ closure (Set.range (ContinuousMap.toLp 2 μ ℂ :
      C(UG n, EuclideanSpace ℂ (Fin N)) →L[ℂ] LiftSpace n N μ)) := hdr ψ
  exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact hrange g)
    (Submodule.isClosed_topologicalClosure D) this

end

end P2M_c42dae66

open P2M_c42dae66

theorem solution (n N : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∃ K : ℕ → Submodule ℂ (LiftSpace n N μ),
      Monotone K ∧
      (∀ d, FiniteDimensional ℂ (K d)) ∧
      (∀ d (W : Matrix.unitaryGroup (Fin n) ℂ)
        (ψ : LiftSpace n N μ), ψ ∈ K d → regRep μ W ψ ∈ K d) ∧
      Dense (⋃ d, (K d : Set (LiftSpace n N μ))) :=
  ⟨Kd μ N, Kd_mono μ N, Kd_fin μ N, fun d W ψ hψ => Kd_inv μ N d W ψ hψ, Kd_dense μ N⟩
