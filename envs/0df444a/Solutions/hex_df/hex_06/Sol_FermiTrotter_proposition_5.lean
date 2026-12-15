-- Prove2me | solution 1 for FermiTrotter.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:47:57.537962+00:00
-- url     : https://prove2.me/submissions/36a1b155-b491-4da1-b381-c90554260100

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- A vector lies in the η-electron subspace iff its coordinates vanish off weight `η`. -/
theorem mem_etaSpace_iff {n η : ℕ} (ψ : Vec n) :
    ψ ∈ etaSpace n η ↔ ∀ c : RealTsirelson.Fock n, weight c ≠ η → ψ c = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      intro c hc
      have : c ≠ d := fun h => hc (h ▸ hd)
      simp [basisVec, this]
    | zero => intro c _; simp
    | add x y _ _ hx hy => intro c hc; simp [hx c hc, hy c hc]
    | smul a x _ hx => intro c hc; simp [hx c hc]
  · intro h
    have hψ : ψ = ∑ c, ψ c • basisVec c := by
      ext d
      simp [basisVec, Pi.single_apply]
    rw [hψ]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : weight c = η
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · simp [h c hc]


theorem act_mul {n : ℕ} (X Y : Op n) (v : Vec n) : act (X * Y) v = act X (act Y v) := by
  simp [act]

theorem act_smul {n : ℕ} (X : Op n) (c : ℂ) (v : Vec n) : act X (c • v) = c • act X v := by
  simp [act]

theorem term_le_bound {n η : ℕ} (X : Op n) (ψ φ : etaStates n η) :
    ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm ψ.1
  rw [ψ.2.2, mul_one] at h
  calc ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ ‖φ.1‖ * ‖act X ψ.1‖ := norm_inner_le_norm _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ := by rw [φ.2.2, one_mul]; exact h

theorem inner_sup_le {n η : ℕ} (X : Op n) (ψ : etaStates n η) :
    ⨆ φ : etaStates n η, ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ :=
  Real.iSup_le (fun φ => term_le_bound X ψ φ) (norm_nonneg _)

theorem le_seminorm {n η : ℕ} (X : Op n) (ψ φ : etaStates n η) :
    ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ seminorm η X := by
  refine le_trans ?_ (le_ciSup ⟨_, Set.forall_mem_range.2 (inner_sup_le X)⟩ ψ)
  exact le_ciSup ⟨_, Set.forall_mem_range.2 (term_le_bound X ψ)⟩ φ

theorem seminorm_nonneg {n η : ℕ} (X : Op n) : 0 ≤ seminorm η X :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

theorem seminorm_le {n η : ℕ} (X : Op n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ φ : etaStates n η, ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ C) : seminorm η X ≤ C :=
  Real.iSup_le (fun ψ => Real.iSup_le (fun φ => h ψ φ) hC) hC

theorem norm_act_le_seminorm {n η : ℕ} (X : Op n) (hX : IsNumberPreserving X) (v : Vec n)
    (hv : v ∈ etaSpace n η) : ‖act X v‖ ≤ seminorm η X * ‖v‖ := by
  by_cases h0 : v = 0
  · subst h0; simp [act]
  by_cases h1 : act X v = 0
  · rw [h1, norm_zero]; exact mul_nonneg (seminorm_nonneg X) (norm_nonneg _)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 h0
  have hw0 : 0 < ‖act X v‖ := norm_pos_iff.2 h1
  let ψ : etaStates n η := ⟨(‖v‖⁻¹ : ℂ) • v, Submodule.smul_mem _ _ hv, by
    rw [norm_smul]; simp [hv0.ne']⟩
  let φ : etaStates n η := ⟨(‖act X v‖⁻¹ : ℂ) • act X v, Submodule.smul_mem _ _ (hX η v hv), by
    rw [norm_smul]; simp [hw0.ne']⟩
  have key := le_seminorm X ψ φ
  have hval : ‖⟪φ.1, act X ψ.1⟫_ℂ‖ = ‖act X v‖ / ‖v‖ := by
    simp only [ψ, φ, act_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_mul, norm_inv, Complex.norm_real, RCLike.norm_conj, norm_norm, norm_pow]
    field_simp
    simp
  rw [hval, div_le_iff₀ hv0] at key
  exact key

theorem act_etaProj_apply {n η : ℕ} (v : Vec n) (c : RealTsirelson.Fock n) :
    act (etaProj n η) v c = if weight c = η then v c else 0 := by
  simp [act, etaProj, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

theorem act_etaProj_mem {n η : ℕ} (v : Vec n) : act (etaProj n η) v ∈ etaSpace n η := by
  rw [mem_etaSpace_iff]
  intro c hc
  rw [act_etaProj_apply, if_neg hc]

theorem act_etaProj_of_mem {n η : ℕ} (v : Vec n) (hv : v ∈ etaSpace n η) :
    act (etaProj n η) v = v := by
  ext c
  rw [act_etaProj_apply]
  split_ifs with hc
  · rfl
  · exact ((mem_etaSpace_iff v).1 hv c hc).symm

theorem norm_act_etaProj_le {n η : ℕ} (v : Vec n) : ‖act (etaProj n η) v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => ?_)
  rw [act_etaProj_apply]
  split_ifs
  · exact le_rfl
  · simp

end FermiTrotter

open FermiTrotter in
theorem solution (n η : ℕ) (hη : η ≤ n) (X : Op n) (hX : IsNumberPreserving X) :
    seminorm η X = opNorm (X * etaProj n η) := by
  refine le_antisymm ?_ ?_
  · refine seminorm_le _ (norm_nonneg _) fun ψ φ => ?_
    have h := term_le_bound (X * etaProj n η) ψ φ
    rwa [act_mul, act_etaProj_of_mem _ ψ.2.1] at h
  · refine ContinuousLinearMap.opNorm_le_bound _ (seminorm_nonneg X) fun v => ?_
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (X * etaProj n η) v = act X (act (etaProj n η) v) := by
      rw [← act_mul]; rfl
    rw [h1]
    calc ‖act X (act (etaProj n η) v)‖ ≤ seminorm η X * ‖act (etaProj n η) v‖ :=
          norm_act_le_seminorm X hX _ (act_etaProj_mem v)
      _ ≤ seminorm η X * ‖v‖ :=
          mul_le_mul_of_nonneg_left (norm_act_etaProj_le v) (seminorm_nonneg X)
