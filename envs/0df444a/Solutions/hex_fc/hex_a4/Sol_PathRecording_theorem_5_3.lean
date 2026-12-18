-- Prove2me | solution 1 for PathRecording.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:46:35.163697+00:00
-- url     : https://prove2.me/submissions/632a3b68-d6e4-4fbe-b807-b22a74c840be

import Mathlib
import Definitions.hex_68.hex_2f.Def_PathRecording_adversary
import Definitions.hex_fb.hex_f5.Def_PathRecording_fourier
import Theorems.hex_e5.hex_d8.Thm_PathRecording_claim_5_4
import Theorems.hex_93.hex_40.Thm_PathRecording_lemma_5_5
import Theorems.hex_ab.hex_01.Thm_PathRecording_claim_5_6
import Theorems.hex_12.hex_45.Thm_PathRecording_first_claim

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PathRecording
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal Kronecker ComplexConjugate

section lin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N}

private lemma gammaF_lin {t : ℕ} (S : SchurWeylData ρ t) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (f : ι → Lp ℂ 2 μ) : gammaF μ S (∑ i, c i • f i) = ∑ i, c i • gammaF μ S (f i) := by
  unfold gammaF fourierTrunc
  have : (fun b => ⟪matrixCoeff μ S b, ∑ i, c i • f i⟫_ℂ) =
      ∑ i, c i • fun b => ⟪matrixCoeff μ S b, f i⟫_ℂ := by
    funext b
    simp [inner_sum, inner_smul_right, Finset.sum_apply]
  rw [this, Matrix.mulVec_sum]
  simp [Matrix.mulVec_smul]

private lemma gammaF_smul {t : ℕ} (S : SchurWeylData ρ t) (c : ℂ) (f : Lp ℂ 2 μ) :
    gammaF μ S (c • f) = c • gammaF μ S f := by
  unfold gammaF fourierTrunc
  have : (fun b => ⟪matrixCoeff μ S b, c • f⟫_ℂ) = c • fun b => ⟪matrixCoeff μ S b, f⟫_ℂ := by
    funext b
    simp [inner_smul_right]
  rw [this, Matrix.mulVec_smul]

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

private lemma oracle_single (φ : Fin N → Lp ℂ 2 μ) (y x : Fin N) (g : Lp ℂ 2 μ) :
    oracle μ ρ (Pi.single x g) y = (entryLinf μ ρ y x • g : Lp ℂ 2 μ) := by
  unfold oracle
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    rw [Pi.single_eq_of_ne hx']
    exact Lp.smul_zero _ _ _
  · simp

private lemma smul_theta {t : ℕ} (y x : Fin N) (v : PathIdx N t → ℂ) :
    (entryLinf μ ρ y x • theta μ ρ t v : Lp ℂ 2 μ) =
      theta μ ρ (t + 1) (append t x y *ᵥ v) := by
  have hE : ∀ p, (entryLinf μ ρ y x • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      theta μ ρ (t + 1) (append t x y *ᵥ Pi.single p 1) := by
    intro p
    have h := congrFun (PathRecording.claim_5_6 μ ρ t x p) y
    rw [oracle_single μ (fun _ => 0) y x] at h
    exact h
  rw [theta_mulVec μ]
  unfold theta
  have : (entryLinf μ ρ y x • ∑ p, v p • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      smulHom μ (entryLinf μ ρ y x) (∑ p, v p • thetaVec μ ρ t p) := rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (entryLinf μ ρ y x • (v p • thetaVec μ ρ t p) : Lp ℂ 2 μ) = _
  rw [← Lp.smul_comm, hE p]
  rfl

private lemma oracle_mem {i : ℕ} (S : (t : ℕ) → SchurWeylData ρ t) (φ : Fin N → Lp ℂ 2 μ)
    (hφ : ∀ x, φ x ∈ matrixCoeffSpace μ (S i)) (y : Fin N) :
    oracle μ ρ φ y ∈ matrixCoeffSpace μ (S (i + 1)) := by
  have hpre : ∀ x, ∃ w, theta μ ρ i w = φ x := fun x => by
    have h := hφ x
    rw [← SetLike.mem_coe, ← (lemma_5_5 μ (S i)).2.1] at h
    exact h
  choose w hw using hpre
  have : oracle μ ρ φ y = theta μ ρ (i + 1) (∑ x, append i x y *ᵥ w x) := by
    rw [theta_sum μ]
    unfold oracle
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hw x, smul_theta μ]
  rw [this, ← SetLike.mem_coe, ← (lemma_5_5 μ (S (i + 1))).2.1]
  exact ⟨_, rfl⟩

end lin

section base

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N}

private lemma oneLp_eq : oneLp μ = theta μ ρ 0 (fun _ => 1) := by
  unfold theta
  rw [Finset.sum_eq_single (default : PathIdx N 0) (fun b _ hb => absurd (Subsingleton.elim b _) hb)
    (by simp), one_smul]
  unfold thetaVec oneLp
  congr 1

private lemma dSH_mul_dS {t : ℕ} (S : SchurWeylData ρ t) : S.doubleSchurᴴ * S.doubleSchur = 1 := by
  unfold SchurWeylData.doubleSchur
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, S.schur_isometry]
  have h2 : (S.schur.map star)ᴴ * S.schur.map star = 1 := by
    ext i j
    have h := congrFun (congrFun S.schur_isometry i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
    have e : ∑ k, star (star (S.schur k i)) * star (S.schur k j) =
        star (∑ k, star (S.schur k i) * S.schur k j) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star]
      ring
    rw [e, h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  rw [h2, Matrix.one_kronecker_one]

include μ in
private lemma base_W0 (S0 : SchurWeylData ρ 0) : S0.reweight * S0.omega = 1 := by
  have hcard : Fintype.card S0.SchurIdx = 1 := by
    have h1 := congrArg Matrix.trace S0.schur_isometry
    rw [Matrix.trace_mul_comm, S0.schur_coisometry, Matrix.trace_one, Matrix.trace_one] at h1
    have h3 : Fintype.card (Fin 0 → Fin N) = 1 := by simp
    rw [h3] at h1
    exact_mod_cast h1
  obtain ⟨s0, hs0⟩ := Fintype.card_eq_one_iff.1 hcard
  have hl : ∀ l : S0.ι, l = s0.1 := fun l => by
    have hG := (S0.irrep_irreducible l).1
    have hA := S0.dA_pos l
    exact congrArg Sigma.fst (hs0 ⟨l, (⟨0, hG⟩, ⟨0, hA⟩)⟩)
  have hA1 : S0.dA s0.1 = 1 := by
    have : Fintype.card (Fin (S0.dA s0.1)) = 1 := Fintype.card_eq_one_iff.2 ⟨s0.2.2, fun T => by
      have h' : (⟨s0.1, (s0.2.1, T)⟩ : S0.SchurIdx) = ⟨s0.1, s0.2⟩ :=
        (hs0 _).trans (Sigma.eta s0).symm
      exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 h').2)⟩
    simpa using this
  have hG1 : S0.dG s0.1 = 1 := by
    have : Fintype.card (Fin (S0.dG s0.1)) = 1 := Fintype.card_eq_one_iff.2 ⟨s0.2.1, fun X => by
      have h' : (⟨s0.1, (X, s0.2.2)⟩ : S0.SchurIdx) = ⟨s0.1, s0.2⟩ :=
        (hs0 _).trans (Sigma.eta s0).symm
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.1 h').2)⟩
    simpa using this
  -- W = 1
  have hW : S0.reweight = 1 := by
    unfold SchurWeylData.reweight
    rw [Finset.sum_eq_single s0.1 (fun l _ hl' => absurd (hl l) hl') (by simp), hA1, hG1]
    have hP : S0.blockProjHat s0.1 = 1 := by
      unfold SchurWeylData.blockProjHat
      rw [← Matrix.diagonal_one]
      congr 1
      funext a
      rw [if_pos (hl a.1)]
    unfold SchurWeylData.blockProj2
    rw [hP, Matrix.one_kronecker_one, Matrix.mul_one, dSH_mul_dS]
    simp
  -- Ω = 1
  have hΩ : S0.omega = 1 := by
    obtain ⟨hΓ1, hΓ2, -, -⟩ := claim_5_4 μ S0
    set p0 : PathIdx N 0 := default
    have hp : ∀ p : PathIdx N 0, p = p0 := fun p => Subsingleton.elim _ _
    have hrow : ∀ b b' : S0.TabIdx, star (S0.Gamma p0 b) * S0.Gamma p0 b' = (1 : Matrix S0.TabIdx S0.TabIdx ℂ) b b' := by
      intro b b'
      have h := congrFun (congrFun hΓ1 b) b'
      rw [Matrix.mul_apply, Finset.sum_eq_single p0 (fun p _ hp' => absurd (hp p) hp') (by simp)] at h
      simpa [Matrix.conjTranspose_apply] using h
    have hsub : ∀ b b' : S0.TabIdx, b = b' := by
      intro b b'
      by_contra hne
      have h1 := hrow b b'
      have h2 := hrow b b
      have h3 := hrow b' b'
      rw [Matrix.one_apply_ne hne] at h1
      rw [Matrix.one_apply_eq] at h2 h3
      have : star (S0.Gamma p0 b) * S0.Gamma p0 b' * (star (S0.Gamma p0 b') * S0.Gamma p0 b) = 1 := by
        calc star (S0.Gamma p0 b) * S0.Gamma p0 b' * (star (S0.Gamma p0 b') * S0.Gamma p0 b)
            = (star (S0.Gamma p0 b) * S0.Gamma p0 b) * (star (S0.Gamma p0 b') * S0.Gamma p0 b') := by ring
          _ = 1 := by rw [h2, h3, one_mul]
      rw [h1, zero_mul] at this
      exact zero_ne_one this
    set b0 : S0.TabIdx := ⟨s0.1, (s0.2.1, s0.2.1)⟩
    ext p p'
    rw [hp p, hp p', ← hΓ2, Matrix.mul_apply,
      Finset.sum_eq_single b0 (fun b _ hb => absurd (hsub b b0) hb) (by simp)]
    have := hrow b0 b0
    rw [Matrix.one_apply_eq] at this
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq]
    rw [mul_comm]
    exact this
  rw [hW, hΩ, Matrix.mul_one]

private lemma base_gamma (S0 : SchurWeylData ρ 0) : gammaF μ S0 (oneLp μ) = fun _ => 1 := by
  rw [oneLp_eq μ (ρ := ρ), (lemma_5_5 μ S0).2.2, base_W0 μ S0, Matrix.one_mulVec]

end base

section runs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N}

private lemma inv_run (S : (t : ℕ) → SchurWeylData ρ t) (B : Type) [Fintype B] [DecidableEq B]
    (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ) (ψ : Fin N × B → ℂ) (i : ℕ) :
    ∀ k, uncompressedRun μ B ρ A ψ i k ∈ matrixCoeffSpace μ (S i) ∧
      ∀ p, gammaF μ (S i) (uncompressedRun μ B ρ A ψ i k) p = pathRun B S A ψ i (k, p) := by
  induction i with
  | zero =>
    intro k
    refine ⟨?_, fun p => ?_⟩
    · show ψ k • oneLp μ ∈ _
      apply Submodule.smul_mem
      rw [oneLp_eq μ (ρ := ρ), ← SetLike.mem_coe, ← (lemma_5_5 μ (S 0)).2.1]
      exact ⟨_, rfl⟩
    · show gammaF μ (S 0) (ψ k • oneLp μ) p = ψ k
      rw [gammaF_smul, base_gamma]
      simp
  | succ i ih =>
    intro k
    set L := localApply μ B (A i : Matrix (Fin N × B) (Fin N × B) ℂ)
      (uncompressedRun μ B ρ A ψ i) with hL
    have hLmem : ∀ j, L j ∈ matrixCoeffSpace μ (S i) := fun j =>
      Submodule.sum_mem _ fun k' _ => Submodule.smul_mem _ _ (ih k').1
    have hU : uncompressedRun μ B ρ A ψ (i + 1) k = oracle μ ρ (fun x => L (x, k.2)) k.1 := rfl
    refine ⟨?_, fun p => ?_⟩
    · rw [hU]
      exact oracle_mem μ S _ (fun x => hLmem (x, k.2)) k.1
    · rw [hU]
      have hfc := congrFun (first_claim μ S i (fun x => L (x, k.2)) (fun x => hLmem (x, k.2)))
        (k.1, p)
      simp only [] at hfc
      rw [hfc]
      have hg : ∀ x p', gammaF μ (S i) (L (x, k.2)) p' =
          ∑ k', (A i : Matrix (Fin N × B) (Fin N × B) ℂ) (x, k.2) k' * pathRun B S A ψ i (k', p') := by
        intro x p'
        rw [hL]
        unfold localApply
        rw [gammaF_lin]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, (ih _).2]
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      simp only [hg]
      rfl

/-- The entry `g ↦ ⟨y|ρ(g)|x⟩` as a continuous function. -/
private noncomputable def entC (y x : Fin N) : C(G, ℂ) :=
  ⟨fun g => ρ.mat g y x, ρ.continuous_mat_apply y x⟩

/-- The fixed-`g` run as a continuous function of `g`. -/
private noncomputable def runC (B : Type) [Fintype B] [DecidableEq B]
    (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ) (ψ : Fin N × B → ℂ) :
    ℕ → (Fin N × B → C(G, ℂ))
  | 0 => fun k => ContinuousMap.const G (ψ k)
  | i + 1 => fun k => ∑ x, entC (ρ := ρ) k.1 x *
      ∑ k', (A i : Matrix (Fin N × B) (Fin N × B) ℂ) (x, k.2) k' • runC B A ψ i k'

private lemma runC_apply (B : Type) [Fintype B] [DecidableEq B]
    (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ) (ψ : Fin N × B → ℂ) (g : G) (i : ℕ) :
    ∀ k, runC (ρ := ρ) B A ψ i k g = fixedRun B ρ g A ψ i k := by
  induction i with
  | zero => intro k; rfl
  | succ i ih =>
    intro k
    simp only [runC, fixedRun, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

private lemma smul_toLp (f g : C(G, ℂ)) :
    HSMul.hSMul (γ := Lp ℂ 2 μ) (ContinuousMap.toLp ∞ μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g) =
      ContinuousMap.toLp 2 μ ℂ (f * g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (ContinuousMap.toLp ∞ μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * g)] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4]
  simp [smul_eq_mul]

private lemma run_eq (B : Type) [Fintype B] [DecidableEq B]
    (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ) (ψ : Fin N × B → ℂ) (i : ℕ) :
    ∀ k, uncompressedRun μ B ρ A ψ i k = ContinuousMap.toLp 2 μ ℂ (runC (ρ := ρ) B A ψ i k) := by
  induction i with
  | zero =>
    intro k
    show ψ k • oneLp μ = _
    unfold oneLp
    rw [← map_smul]
    congr 1
    ext g
    simp [runC]
  | succ i ih =>
    intro k
    show oracleAB μ B ρ (localApply μ B (A i : Matrix (Fin N × B) (Fin N × B) ℂ)
      (uncompressedRun μ B ρ A ψ i)) k = _
    unfold oracleAB localApply
    simp only [ih]
    rw [runC, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_toLp μ, map_sum]
    simp_rw [map_smul]
    rfl

end runs

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, Theorem 5.3 (Correctness of the path-recording oracle), p.63, with Theorem 1.5(3),
p.12. Let `G` be a compact group with Haar probability measure `μ`, `ρ : G → U(N)` a continuous
unitary representation and `S` any family of Schur–Weyl data (Schur transforms) of the `ρ^{⊗t}`.
For every `t`, the explicit partial isometry `Γ_t = (Schur_t† ⊗ Schur_tᵀ) E_t` satisfies:
1. `Γ_t† Γ_t = I_{Tab_t}` and `Γ_t Γ_t† = Ω_{𝒜_t}` (Claim 5.4);
2. `Q^{Path}_{ρ,t+1} (I_V ⊗ Γ_t F) = (I_V ⊗ Γ_{t+1} F) Q_ρ` on `V ⊗ F⁻¹(Tab_t)` (5.12);
3. for every `t`-query algorithm (any finite workspace `B`, unitaries `A`, start state `ψ`),
   `(I ⊗ Γ_t F)` maps its final state against `Q_ρ` (from `ψ ⊗ |1⟩`) to its final state against
   `Q^{Path}_ρ` (from `ψ ⊗ |∅⟩`);
4. the two final states have the same reduced state on the algorithm's registers;
5. that reduced state is the Haar average `E_{g∼μ} |A^{ρ(g)}ψ⟩⟨A^{ρ(g)}ψ|`.

**Formalization Note.** `Γ_t F` is `gammaF μ (S t)` (`F` truncated to `Tab_t`, where `Γ_t` is
supported); `F⁻¹(Tab_t)` is `matrixCoeffSpace μ (S t)`. The run semantics and the reduced states
are those of the `adversary` definitions. -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {N : ℕ} (ρ : UnitaryRep G N) (S : (t : ℕ) → SchurWeylData ρ t) (t : ℕ) :
    ((S t).Gammaᴴ * (S t).Gamma = 1 ∧ (S t).Gamma * (S t).Gammaᴴ = (S t).omega) ∧
    (∀ φ : Fin N → Lp ℂ 2 μ, (∀ x, φ x ∈ matrixCoeffSpace μ (S t)) →
      (fun q : Fin N × PathIdx N (t + 1) => gammaF μ (S (t + 1)) (oracle μ ρ φ q.1) q.2) =
        pathOracle (S t) (S (t + 1)) *ᵥ fun q : Fin N × PathIdx N t => gammaF μ (S t) (φ q.1) q.2) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B] (A : ℕ → Matrix.unitaryGroup (Fin N × B) ℂ)
        (ψ : Fin N × B → ℂ),
      (fun q : (Fin N × B) × PathIdx N t => gammaF μ (S t) (uncompressedRun μ B ρ A ψ t q.1) q.2) =
          pathRun B S A ψ t ∧
        reducedUnc μ B (uncompressedRun μ B ρ A ψ t) = reducedPath B (pathRun B S A ψ t) ∧
        haarAverage μ B ρ A ψ t = reducedPath B (pathRun B S A ψ t)) := by
  refine ⟨⟨(claim_5_4 μ (S t)).1, (claim_5_4 μ (S t)).2.1⟩, fun φ hφ => first_claim μ S t φ hφ, ?_⟩
  intro B _ _ A ψ
  have hinv := inv_run μ S B A ψ t
  have h1 : (fun q : (Fin N × B) × PathIdx N t =>
      gammaF μ (S t) (uncompressedRun μ B ρ A ψ t q.1) q.2) = pathRun B S A ψ t := by
    funext q
    exact (hinv q.1).2 q.2
  have h2 : reducedUnc μ B (uncompressedRun μ B ρ A ψ t) = reducedPath B (pathRun B S A ψ t) := by
    ext k k'
    simp only [reducedUnc, reducedPath, Matrix.of_apply]
    rw [← (claim_5_4 μ (S t)).2.2.1 _ (hinv k').1 _ (hinv k).1]
    simp only [dotProduct, Pi.star_apply, (hinv _).2]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  refine ⟨h1, h2, ?_⟩
  rw [← h2]
  ext k k'
  simp only [haarAverage, reducedUnc, Matrix.of_apply]
  rw [run_eq μ B A ψ t k, run_eq μ B A ψ t k', ContinuousMap.inner_toLp]
  congr 1
  funext g
  rw [runC_apply, runC_apply]
  rfl
