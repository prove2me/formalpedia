-- Prove2me | solution 1 for PathRecording.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:51:17.309774+00:00
-- url     : https://prove2.me/submissions/0dcc7f8c-06b0-4f87-b98c-5d97750a115c

import Mathlib
import Definitions.hex_55.hex_3e.Def_PathRecording_Supplement_matOracle
import Definitions.hex_0f.hex_f5.Def_PathRecording_Supplement_CGPair

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PathRecording PathRecording.Supplement
open Matrix MeasureTheory
open scoped ENNReal Kronecker

universe u v

section cg

variable {G : Type u} [Group G] [TopologicalSpace G]

private lemma cg_entry (Ĝ : GHat.{u, v} G) (P : CGPair Ĝ) (a c : Ĝ.Charge) (g : G)
    (Y X : Fin (Ĝ.dim a)) (y x : Fin (Ĝ.dim c)) :
    (Ĝ.urep a).mat g Y X * (Ĝ.urep c).mat g y x =
      ∑ bp : P.supp a c, ∑ r : Fin (P.mult a c bp), ∑ Xp : Fin (Ĝ.dim bp), ∑ Yp : Fin (Ĝ.dim bp),
        star (P.cg a c ⟨bp, (r, Yp)⟩ (Y, y)) * (Ĝ.urep bp).mat g Yp Xp *
          P.cg a c ⟨bp, (r, Xp)⟩ (X, x) := by
  have hK : (Ĝ.urep a).mat g ⊗ₖ (Ĝ.urep c).mat g = (P.cg a c)ᴴ *
      (blockDiagonal' fun b : P.supp a c =>
        (1 : Matrix (Fin (P.mult a c b)) (Fin (P.mult a c b)) ℂ) ⊗ₖ (Ĝ.urep b).mat g) *
      P.cg a c := by
    rw [← P.cg_intertwines a c g]
    calc (Ĝ.urep a).mat g ⊗ₖ (Ĝ.urep c).mat g
        = ((P.cg a c)ᴴ * P.cg a c) * ((Ĝ.urep a).mat g ⊗ₖ (Ĝ.urep c).mat g) *
            ((P.cg a c)ᴴ * P.cg a c) := by
          rw [P.cg_isometry, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h := congrFun (congrFun hK (Y, y)) (X, x)
  rw [Matrix.kroneckerMap_apply] at h
  rw [h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun bp _ => ?_
  have hB : ∀ s : Fin (P.mult a c bp) × Fin (Ĝ.dim bp),
      ∑ s' : (Σ b : P.supp a c, Fin (P.mult a c b) × Fin (Ĝ.dim b)),
        star (P.cg a c ⟨bp, s⟩ (Y, y)) *
          (blockDiagonal' fun b : P.supp a c =>
            (1 : Matrix (Fin (P.mult a c b)) (Fin (P.mult a c b)) ℂ) ⊗ₖ (Ĝ.urep b).mat g)
            ⟨bp, s⟩ s' * P.cg a c s' (X, x) =
      ∑ Xp : Fin (Ĝ.dim bp), star (P.cg a c ⟨bp, s⟩ (Y, y)) * (Ĝ.urep bp).mat g s.2 Xp *
        P.cg a c ⟨bp, (s.1, Xp)⟩ (X, x) := by
    intro s
    rw [Fintype.sum_sigma, Finset.sum_eq_single bp]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s.1]
      · refine Finset.sum_congr rfl fun Xp _ => ?_
        simp [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro r _ hr
        apply Finset.sum_eq_zero
        intro Xp _
        simp [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
          Matrix.one_apply_ne (Ne.symm hr)]
      · simp
    · intro b' _ hb'
      apply Finset.sum_eq_zero
      intro z _
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb')]
      simp
    · simp
  simp only [hB]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

end cg

section main

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma smul_toLp (f g : C(G, ℂ)) :
    HSMul.hSMul (γ := Lp ℂ 2 μ) (ContinuousMap.toLp ∞ μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g) =
      ContinuousMap.toLp 2 μ ℂ (f * g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (ContinuousMap.toLp ∞ μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * g)] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4]
  simp [smul_eq_mul]

private lemma matOracle_single' {n : Type*} [Fintype n] [DecidableEq n] (M : C(G, Matrix n n ℂ))
    (x y : n) (f : Lp ℂ 2 μ) :
    matOracle μ M (Pi.single x f) y = (entryLinf' μ M y x • f : Lp ℂ 2 μ) := by
  unfold matOracle
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    rw [Pi.single_eq_of_ne hx']
    exact Lp.smul_zero _ _ _
  · simp

end main

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, Theorem 4.1 (Clebsch–Gordan Updates for Tableau Recordings), p.49, with the
update rule of §4.2 (p.48, Eqs. (4.19)–(4.21), pp.50–51): in the Fourier basis, the uncompressed
representation oracle is the tableau recording update "Clebsch–Gordan transform followed by an
inverse dual Clebsch–Gordan transform". For every complete irrep catalogue `Ĝ`, every compatible
pair `(C, dC)` (Eq. (3.13)), every block-diagonal `ρ = ⨁_i ρ_{µ_i}` (Eq. (4.3)) and every basis
vector `|µ, m, x⟩ ⊗ |λ, X, Y⟩`,
`Q_ρ(|µ, m, x⟩ ⊗ F⁻¹|λ, X, Y⟩) = Σ_{y, λ⁺, r, X⁺, Y⁺} ⟨λ⁺, µ, Y⁺, y| dC† |λ⁺, µ, λ, r, Y⟩ ⟨λ, µ, λ⁺, r, X⁺| C |λ, µ, X, x⟩ · |µ, m, y⟩ ⊗ F⁻¹|λ⁺, X⁺, Y⁺⟩`,
i.e. `Q_ρ (I ⊗ F⁻¹) = (I ⊗ F⁻¹) U_{C,dC}`, equivalently `(I ⊗ F) Q_ρ (I ⊗ F)⁻¹ = U_{C,dC}`.

**Formalization Note.**
* `V = ⨁_i V^{µ_i}_G` has basis `⟨i, x⟩`; the component `i` plays the role of `|µ, m⟩` with
  `µ = µ_i` (repeated labels are the multiplicity space `M_µ`). `Q_ρ = matOracle μ (blockRep Ĝ lab)`,
  which is `Σ_µ |µ⟩⟨µ| ⊗ I_{M_µ} ⊗ Q_{ρ_µ}` (4.3).
* The identity is stated on every basis vector of `V ⊗ Tab(Ĝ)`, with `F⁻¹|λ, X, Y⟩ = coeffFn μ Ĝ ⟨λ,(X,Y)⟩`.
  Both sides are bounded linear maps, so this is the operator identity on all of `V ⊗ Tab(Ĝ)`; the
  update `U_{C,dC}` is the bounded extension of the right-hand side. All labels `λ ∈ Ĝ` are
  allowed, not only those reachable after `t` queries.
* The sum runs over `λ⁺ ∈ supp λ µ`; labels outside it have multiplicity `0`. -/
theorem solution {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (Ĝ : GHat.{u, v} G) (P : CGPair Ĝ) (hP : P.Compatible)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (lab : κ → Ĝ.Charge)
    (i : κ) (x : Fin (Ĝ.dim (lab i))) (b : Ĝ.TabIdx) :
    matOracle μ (blockRep Ĝ lab) (Pi.single ⟨i, x⟩ (coeffFn μ Ĝ b)) =
      ∑ y : Fin (Ĝ.dim (lab i)), ∑ bp : P.supp b.1 (lab i), ∑ r : Fin (P.mult b.1 (lab i) bp),
        ∑ Xp : Fin (Ĝ.dim bp), ∑ Yp : Fin (Ĝ.dim bp),
          P.updateCoeff b.1 (lab i) b.2.1 b.2.2 x y bp r Xp Yp •
            Pi.single (⟨i, y⟩ : Σ j, Fin (Ĝ.dim (lab j))) (coeffFn μ Ĝ ⟨bp.1, (Xp, Yp)⟩) := by
  funext j'
  obtain ⟨j, y'⟩ := j'
  rw [matOracle_single' μ]
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hj : j = i
  · subst hj
    rw [Finset.sum_eq_single y']
    · simp only [Pi.single_eq_same]
      unfold entryLinf' coeffFn
      rw [smul_toLp μ]
      simp_rw [← map_smul]
      simp only [← map_sum]
      congr 1
      ext g
      simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockRep,
        Matrix.blockDiagonal'_apply_eq]
      rw [show (Ĝ.urep (lab j)).mat g y' x * (((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) *
          (Ĝ.urep b.1).mat g b.2.2 b.2.1) = ((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) *
          ((Ĝ.urep b.1).mat g b.2.2 b.2.1 * (Ĝ.urep (lab j)).mat g y' x) by ring]
      rw [cg_entry Ĝ P b.1 (lab j) g b.2.2 b.2.1 y' x]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bp _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun Xp _ => Finset.sum_congr rfl fun Yp _ => ?_
      have hm : P.mult b.1 (lab j) bp ≠ 0 := Nat.pos_iff_ne_zero.1 r.pos
      have hd := P.mem_dsupp b.1 (lab j) bp hm
      unfold CGPair.updateCoeff
      rw [dif_pos hd, hP b.1 (lab j) bp bp.2 hd r Yp y' b.2.2]
      have hbp : (0 : ℝ) < Ĝ.dim bp := by exact_mod_cast Xp.pos
      have hsq : ((Real.sqrt ((Ĝ.dim b.1 : ℝ) / (Ĝ.dim bp : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (Ĝ.dim bp : ℝ) : ℝ) : ℂ) = ((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hbp.le),
          div_mul_cancel₀ _ hbp.ne']
      rw [← hsq]
      ring
    · intro y _ hy
      have hne : (⟨j, y⟩ : Σ j, Fin (Ĝ.dim (lab j))) ≠ ⟨j, y'⟩ := by
        intro h
        exact hy (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      simp [Pi.single_eq_of_ne' hne]
    · simp
  · have h0 : entryLinf' μ (blockRep Ĝ lab) ⟨j, y'⟩ ⟨i, x⟩ = 0 := by
      unfold entryLinf'
      have : (⟨fun g => (blockRep Ĝ lab) g ⟨j, y'⟩ ⟨i, x⟩,
          (continuous_apply _).comp ((continuous_apply _).comp (blockRep Ĝ lab).continuous)⟩ :
          C(G, ℂ)) = 0 := by
        ext g
        simp [blockRep, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
      rw [this, map_zero]
    rw [h0, Lp.zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have hne : (⟨i, y⟩ : Σ j, Fin (Ĝ.dim (lab j))) ≠ ⟨j, y'⟩ := by
      intro h
      exact hj (congrArg Sigma.fst h).symm
    simp [Pi.single_eq_of_ne' hne]
