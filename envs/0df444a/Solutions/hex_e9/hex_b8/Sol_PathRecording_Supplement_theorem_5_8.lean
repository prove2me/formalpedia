-- Prove2me | solution 1 for PathRecording.Supplement.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:03.228991+00:00
-- url     : https://prove2.me/submissions/bc074392-dac4-4aac-8573-bf796a5c6d5a

import Mathlib
import Definitions.hex_fb.hex_f5.Def_PathRecording_fourier
import Definitions.hex_0d.hex_b0.Def_PathRecording_pathOracle
import Definitions.hex_55.hex_3e.Def_PathRecording_Supplement_matOracle
import Definitions.hex_4f.hex_98.Def_PathRecording_Supplement_pathOracleT
import Theorems.hex_93.hex_40.Thm_PathRecording_lemma_5_5
import Theorems.hex_e5.hex_d8.Thm_PathRecording_claim_5_4
import Theorems.hex_bc.hex_33.Thm_PathRecording_omega_reweightPlus

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PathRecording PathRecording.Supplement
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal

section aux

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N}

private lemma theta_sum {t : ℕ} {ι : Type} [Fintype ι] (u : ι → PathIdx N t → ℂ) :
    theta μ ρ t (∑ i, u i) = ∑ i, theta μ ρ t (u i) := by
  unfold theta
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma theta_mulVec {t t' : ℕ} (A : Matrix (PathIdx N t') (PathIdx N t) ℂ)
    (v : PathIdx N t → ℂ) :
    theta μ ρ t' (A *ᵥ v) = ∑ p, v p • theta μ ρ t' (A *ᵥ Pi.single p 1) := by
  unfold theta
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- `Lp ∞ • ·` as an additive map. -/
private noncomputable def smulHom (e : Lp ℂ ⊤ μ) : Lp ℂ 2 μ →+ Lp ℂ 2 μ where
  toFun g := (e • g : Lp ℂ 2 μ)
  map_zero' := Lp.smul_zero _ _ _
  map_add' g₁ g₂ := Lp.add_smul e g₁ g₂

private lemma smul_toLp (f g : C(G, ℂ)) :
    HSMul.hSMul (γ := Lp ℂ 2 μ) (ContinuousMap.toLp ∞ μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g) =
      ContinuousMap.toLp 2 μ ℂ (f * g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (ContinuousMap.toLp ∞ μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * g)] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4]
  simp [smul_eq_mul]

private lemma theta_single {t : ℕ} (q : PathIdx N t) :
    theta μ ρ t (Pi.single q 1) = thetaVec μ ρ t q := by
  unfold theta
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private lemma append_single {t : ℕ} (y x : Fin N) (p : PathIdx N t) :
    append t y x *ᵥ Pi.single p 1 =
      Pi.single ((Fin.snoc (α := fun _ => Fin N) p.1 y, Fin.snoc (α := fun _ => Fin N) p.2 x)) 1 := by
  funext q
  simp only [Matrix.mulVec, dotProduct, append, Matrix.of_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma entry_thetaVec {t : ℕ} (y x : Fin N) (p : PathIdx N t) :
    (entryLinf' μ (transposeMap ρ) y x • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      thetaVec μ ρ (t + 1)
        (Fin.snoc (α := fun _ => Fin N) p.1 y, Fin.snoc (α := fun _ => Fin N) p.2 x) := by
  unfold entryLinf' thetaVec
  rw [smul_toLp μ]
  congr 1
  ext g
  simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, transposeMap, Matrix.transpose_apply,
    tensorPow, WildeQIT.Schumacher.tensorPow, Matrix.of_apply]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma matOracle_single (M : C(G, Matrix (Fin N) (Fin N) ℂ)) (x y : Fin N)
    (f : Lp ℂ 2 μ) :
    matOracle μ M (Pi.single x f) y = (entryLinf' μ M y x • f : Lp ℂ 2 μ) := by
  unfold matOracle
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    rw [Pi.single_eq_of_ne hx']
    exact Lp.smul_zero _ _ _
  · simp

private lemma smul_theta' {t : ℕ} (y x : Fin N) (v : PathIdx N t → ℂ) :
    (entryLinf' μ (transposeMap ρ) y x • theta μ ρ t v : Lp ℂ 2 μ) =
      theta μ ρ (t + 1) (append t y x *ᵥ v) := by
  have hE : ∀ p, (entryLinf' μ (transposeMap ρ) y x • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      theta μ ρ (t + 1) (append t y x *ᵥ Pi.single p 1) := by
    intro p
    rw [append_single, theta_single μ, entry_thetaVec μ]
  rw [theta_mulVec μ]
  unfold theta
  have : (entryLinf' μ (transposeMap ρ) y x • ∑ p, v p • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      smulHom μ (entryLinf' μ (transposeMap ρ) y x) (∑ p, v p • thetaVec μ ρ t p) := rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (entryLinf' μ (transposeMap ρ) y x • (v p • thetaVec μ ρ t p) : Lp ℂ 2 μ) = _
  rw [← Lp.smul_comm, hE p]
  rfl

include μ in
private lemma omega_idem {t : ℕ} (S : SchurWeylData ρ t) : S.omega * S.omega = S.omega := by
  obtain ⟨h1, h2, -, -⟩ := claim_5_4 μ S
  rw [← h2]
  calc S.Gamma * S.Gammaᴴ * (S.Gamma * S.Gammaᴴ) = S.Gamma * (S.Gammaᴴ * S.Gamma) * S.Gammaᴴ := by
        simp only [Matrix.mul_assoc]
    _ = S.Gamma * S.Gammaᴴ := by rw [h1, Matrix.mul_one]

include μ in
private lemma key_mat {t : ℕ} (S : SchurWeylData ρ t) :
    S.reweightPlus * S.omega * (S.reweight * S.omega) = S.omega := by
  obtain ⟨hc, hW⟩ := omega_reweightPlus S
  calc S.reweightPlus * S.omega * (S.reweight * S.omega)
      = (S.omega * S.reweightPlus) * S.reweight * S.omega := by
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = S.omega * (S.reweightPlus * S.reweight * S.omega) := by simp only [Matrix.mul_assoc]
    _ = S.omega := by rw [hW, omega_idem μ]

end aux

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, Theorem 5.8 (Transpose path-recording update), pp.67–68. Let `Q_{ρ⊤}` apply
`ρ(g)⊤` (transpose in the fixed basis `B(V)`) to the query register. Then
1. for every `x ∈ B(V)`, `Q_{ρ⊤}(|x⟩ ⊗ Θ_t) = Σ_{y∈B(V)} |y⟩ ⊗ Θ_{t+1} App^{(t)}_{y,x}`, as an
   identity on every `v ∈ Path_t`;
2. for every family of Schur–Weyl data and every `t`,
   `Q^{Path,⊤}_{ρ,t+1} (I_V ⊗ Γ_t F) = (I_V ⊗ Γ_{t+1} F) Q_{ρ⊤}` on inputs in `V ⊗ F⁻¹(Tab_t)`.

**Formalization Note.** `Q_{ρ⊤}` is `matOracle μ (transposeMap ρ)`: `(Q_{ρ⊤}φ)_y = Σ_x ⟨x|ρ(·)|y⟩ φ_x`.
`App^{(t)}_{y,x}` is the published `append t y x` (the reversed pair). A state of
`V ⊗ F⁻¹(Tab_t)` is `φ : Fin N → L²(G)` with every component in `matrixCoeffSpace μ (S t)`;
`(I_V ⊗ Γ_t F)φ` is `(x, p) ↦ (Γ_t F φ_x)_p` (published `gammaF`), exactly as in
`PathRecording.first_claim`. -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] {N : ℕ} (ρ : UnitaryRep G N) :
    (∀ (t : ℕ) (x : Fin N) (v : PathIdx N t → ℂ),
        matOracle μ (transposeMap ρ) (Pi.single x (theta μ ρ t v)) =
          fun y => theta μ ρ (t + 1) (append t y x *ᵥ v)) ∧
    (∀ (S : (t : ℕ) → SchurWeylData ρ t) (t : ℕ) (φ : Fin N → Lp ℂ 2 μ),
        (∀ x, φ x ∈ matrixCoeffSpace μ (S t)) →
        (fun q : Fin N × PathIdx N (t + 1) =>
            gammaF μ (S (t + 1)) (matOracle μ (transposeMap ρ) φ q.1) q.2) =
          pathOracleT (S t) (S (t + 1)) *ᵥ
            fun q : Fin N × PathIdx N t => gammaF μ (S t) (φ q.1) q.2) := by
  refine ⟨fun t x v => ?_, fun S t φ hφ => ?_⟩
  · funext y
    rw [matOracle_single μ, smul_theta' μ]
  · have hpre : ∀ x, ∃ w, theta μ ρ t ((S t).omega *ᵥ w) = φ x := fun x => by
      have h := hφ x
      rw [← SetLike.mem_coe, ← (lemma_5_5 μ (S t)).1] at h
      exact h
    choose w hw using hpre
    obtain ⟨v, hvθ, hvΩ⟩ : ∃ v : Fin N → PathIdx N t → ℂ,
        (∀ x, theta μ ρ t (v x) = φ x) ∧ (∀ x, (S t).omega *ᵥ v x = v x) :=
      ⟨fun x => (S t).omega *ᵥ w x, fun x => hw x,
        fun x => by simp only [Matrix.mulVec_mulVec, omega_idem μ]⟩
    have horc : ∀ y, matOracle μ (transposeMap ρ) φ y =
        theta μ ρ (t + 1) (∑ x, append t y x *ᵥ v x) := by
      intro y
      rw [theta_sum μ]
      unfold matOracle
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hvθ x, smul_theta' μ]
    have hu : (fun q : Fin N × PathIdx N t => gammaF μ (S t) (φ q.1) q.2) =
        fun q => (((S t).reweight * (S t).omega) *ᵥ v q.1) q.2 := by
      funext q
      rw [← hvθ q.1, (lemma_5_5 μ (S t)).2.2]
    rw [hu]
    funext q
    rcases q with ⟨y, q'⟩
    simp only []
    rw [horc y, (lemma_5_5 μ (S (t + 1))).2.2]
    have hR : (pathOracleT (S t) (S (t + 1)) *ᵥ fun q : Fin N × PathIdx N t =>
        (((S t).reweight * (S t).omega) *ᵥ v q.1) q.2) (y, q') =
        ∑ x, (((S (t + 1)).reweight * (S (t + 1)).omega * append t y x * (S t).reweightPlus *
          (S t).omega) *ᵥ (((S t).reweight * (S t).omega) *ᵥ v x)) q' := by
      simp only [Matrix.mulVec, dotProduct, pathOracleT, Matrix.of_apply, Fintype.sum_prod_type]
    rw [hR]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hM : (S (t + 1)).reweight * (S (t + 1)).omega * append t y x * (S t).reweightPlus *
        (S t).omega * ((S t).reweight * (S t).omega) =
        (S (t + 1)).reweight * (S (t + 1)).omega * append t y x * (S t).omega := by
      rw [Matrix.mul_assoc _ (S t).omega, Matrix.mul_assoc _ (S t).reweightPlus,
        ← Matrix.mul_assoc (S t).reweightPlus, key_mat μ]
    have hfin : (((S (t + 1)).reweight * (S (t + 1)).omega * append t y x * (S t).reweightPlus *
        (S t).omega) * ((S t).reweight * (S t).omega)) *ᵥ v x =
        ((S (t + 1)).reweight * (S (t + 1)).omega * append t y x) *ᵥ v x := by
      rw [hM, ← Matrix.mulVec_mulVec, hvΩ]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfin]
