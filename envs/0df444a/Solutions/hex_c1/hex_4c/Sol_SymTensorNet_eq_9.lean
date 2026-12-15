-- Prove2me | solution 1 for SymTensorNet.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:34.983384+00:00
-- url     : https://prove2.me/submissions/672d5fa9-b620-43f2-8efb-3188aa32ed11

import Mathlib
import Definitions.hex_5b.hex_b9.Def_SymTensorNet_FusionData
open Matrix
open SymTensorNet
universe u v w
open scoped Kronecker

theorem rep_star {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix.unitaryGroup (n) ℂ) (g : G) :
    star (ρ g : Matrix (n) (n) ℂ) = (ρ g⁻¹ : Matrix (n) (n) ℂ) := by
  have : (ρ g)⁻¹ = star (ρ g) := (Unitary.star_eq_inv _).symm
  rw [map_inv, this]
  rfl

theorem rep_star_mul {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix.unitaryGroup (n) ℂ) (g : G) :
    (ρ g : Matrix (n) (n) ℂ)ᴴ * (ρ g : Matrix (n) (n) ℂ) = 1 := by
  have := (Matrix.mem_unitaryGroup_iff'.mp (ρ g).2)
  exact this

theorem unitary_equiv {G : Type*} [Group G] {k d : ℕ}
    (σ : G →* Matrix.unitaryGroup (Fin k) ℂ) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (hρ : IsIrrep ρ) (h : RepEquiv σ ρ) :
    ∃ T0 : Matrix (Fin k) (Fin d) ℂ, T0ᴴ * T0 = 1 ∧ T0 * T0ᴴ = 1 ∧
      ∀ g, (σ g : Matrix (Fin k) (Fin k) ℂ) * T0 = T0 * (ρ g : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨T, Y, hTY, hYT, hint⟩ := h
  have hd : 0 < d := hρ.1
  have hadj : ∀ g, Tᴴ * (σ g : Matrix (Fin k) (Fin k) ℂ) = (ρ g : Matrix (Fin d) (Fin d) ℂ) * Tᴴ := by
    intro g
    have h1 := congrArg Matrix.conjTranspose (hint g⁻¹)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h1
    have e1 : (σ g⁻¹ : Matrix (Fin k) (Fin k) ℂ)ᴴ = σ g := by
      rw [show (σ g⁻¹ : Matrix (Fin k) (Fin k) ℂ)ᴴ = star (σ g⁻¹ : Matrix (Fin k) (Fin k) ℂ) from rfl,
        rep_star σ g⁻¹, inv_inv]
    have e2 : (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ)ᴴ = ρ g := by
      rw [show (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ)ᴴ = star (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ) from rfl,
        rep_star ρ g⁻¹, inv_inv]
    rw [e1, e2] at h1
    exact h1
  set H := Tᴴ * T with hH
  have hcomm : ∀ g, H * (ρ g : Matrix (Fin d) (Fin d) ℂ) = (ρ g : Matrix (Fin d) (Fin d) ℂ) * H := by
    intro g
    rw [hH, Matrix.mul_assoc, ← hint g, ← Matrix.mul_assoc, hadj g, Matrix.mul_assoc]
  -- Schur
  have : Nontrivial (Fin d → ℂ) := ⟨⟨0, Function.update 0 ⟨0, hd⟩ 1, by
    intro h0
    have := congrFun h0 ⟨0, hd⟩
    simp at this⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' H)
  have hex := hμ.exists_hasEigenvector
  obtain ⟨v0, hv0⟩ := hex
  have hscal : H = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hinv : ∀ (g : G), ∀ v ∈ Module.End.eigenspace (Matrix.toLin' H) μ,
        (ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' H) μ := by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      simp only [Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, hcomm g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have hE : Module.End.eigenspace (Matrix.toLin' H) μ = ⊤ := by
      rcases hρ.2 (Module.End.eigenspace (Matrix.toLin' H) μ) hinv with h1 | h1
      · exfalso
        have := Module.End.mem_eigenspace_iff.mpr hv0.apply_eq_smul
        rw [h1] at this
        exact hv0.2 (by simpa using this)
      · exact h1
    ext i j
    have hj := (Module.End.mem_eigenspace_iff).mp (hE ▸ Submodule.mem_top : Pi.single j (1:ℂ) ∈ Module.End.eigenspace (Matrix.toLin' H) μ)
    have := congrFun hj i
    simp [Pi.single_apply, Matrix.one_apply] at this ⊢
    rw [this]
  -- positivity of the scalar
  let j0 : Fin d := ⟨0, hd⟩
  set s : ℝ := ∑ i, Complex.normSq (T i j0) with hs
  have hμs : μ = (s : ℂ) := by
    have h1 : H j0 j0 = μ := by rw [hscal]; simp
    rw [← h1, hH, Matrix.mul_apply]
    rw [hs]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  have hs0 : 0 < s := by
    rcases (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (T i j0)) : 0 ≤ s).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ i, T i j0 = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (T i j0))).mp h.symm i (Finset.mem_univ _)
        exact Complex.normSq_eq_zero.mp this
      have h1 : (Y * T) j0 j0 = 1 := by rw [hYT]; simp
      rw [Matrix.mul_apply] at h1
      simp [hz] at h1
  set r : ℝ := Real.sqrt s with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hs0
  have hr2 : r * r = s := Real.mul_self_sqrt hs0.le
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h1 : (((r : ℂ)⁻¹) • T)ᴴ * (((r : ℂ)⁻¹) • T) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hH, hscal, hμs]
    have : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by simp
    rw [this, smul_smul]
    have : (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (s : ℂ) = 1 := by
      rw [← hr2]; push_cast; field_simp
    rw [this, one_smul]
  have hY : ((r : ℂ)⁻¹ • T) * ((r : ℂ) • Y) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hTY, inv_mul_cancel₀ hrc, one_smul]
  refine ⟨((r : ℂ)⁻¹) • T, h1, ?_, ?_⟩
  · have : (((r : ℂ)⁻¹) • T)ᴴ = (r : ℂ) • Y := by
      calc (((r : ℂ)⁻¹) • T)ᴴ = (((r : ℂ)⁻¹) • T)ᴴ * (((r : ℂ)⁻¹ • T) * ((r : ℂ) • Y)) := by
            rw [hY, Matrix.mul_one]
        _ = ((((r : ℂ)⁻¹) • T)ᴴ * (((r : ℂ)⁻¹) • T)) * ((r : ℂ) • Y) := by rw [Matrix.mul_assoc]
        _ = (r : ℂ) • Y := by rw [h1, Matrix.one_mul]
    rw [this]; exact hY
  · intro g
    rw [Matrix.mul_smul, Matrix.smul_mul, hint g]
theorem isoX {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → ℂ)) :
    ∃ (k : ℕ) (X : Matrix (ι) (Fin k) ℂ), Xᴴ * X = 1 ∧ (∀ c, X *ᵥ c ∈ W) ∧
      ∀ v ∈ W, X *ᵥ (Xᴴ *ᵥ v) = v := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let W' : Submodule ℂ (EuclideanSpace ℂ (ι)) := W.comap e.toLinearMap
  let b := stdOrthonormalBasis ℂ W'
  have hinner : ∀ x y : EuclideanSpace ℂ (ι), inner ℂ x y = star (e x) ⬝ᵥ (e y) := by
    intro x y
    simp [PiLp.inner_apply, dotProduct, e, mul_comm]
  refine ⟨_, Matrix.of fun i j => e (b j : EuclideanSpace ℂ (ι)) i, ?_, ?_, ?_⟩
  · ext j j'
    have := orthonormal_iff_ite.mp b.orthonormal j j'
    have h2 : inner ℂ (b j : EuclideanSpace ℂ (ι)) (b j') = inner ℂ (b j) (b j') :=
      Submodule.coe_inner _ _ _
    rw [← h2, hinner] at this
    rw [Matrix.one_apply, ← this, Matrix.mul_apply]
    simp [dotProduct]
  · intro c
    have h : (Matrix.of fun i j => e (b j : EuclideanSpace ℂ (ι)) i) *ᵥ c
        = e (∑ j, c j • (b j : EuclideanSpace ℂ (ι))) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h]
    have : (∑ j, c j • (b j : EuclideanSpace ℂ (ι))) ∈ W' :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (b j).2)
    exact this
  · intro v hv
    have hx : e.symm v ∈ W' := by
      show e (e.symm v) ∈ W
      simpa using hv
    have hrepr := b.sum_repr' (⟨e.symm v, hx⟩ : W')
    have hcoe := congrArg (fun y : W' => (y : EuclideanSpace ℂ (ι))) hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at hcoe
    have h1 : (Matrix.of fun i j => e (b j : EuclideanSpace ℂ (ι)) i)ᴴ *ᵥ v
        = fun j => inner ℂ (b j) (⟨e.symm v, hx⟩ : W') := by
      ext j
      have h3 : inner ℂ (b j) (⟨e.symm v, hx⟩ : W') = inner ℂ (b j : EuclideanSpace ℂ (ι)) (e.symm v) :=
        (Submodule.coe_inner _ _ _)
      rw [h3, hinner]
      simp [Matrix.mulVec, dotProduct]
    rw [h1]
    have h : (Matrix.of fun i j => e (b j : EuclideanSpace ℂ (ι)) i) *ᵥ
        (fun j => inner ℂ (b j) (⟨e.symm v, hx⟩ : W'))
        = e (∑ j, (inner ℂ (b j) (⟨e.symm v, hx⟩ : W')) • (b j : EuclideanSpace ℂ (ι))) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h, hcoe]
    simp

theorem mat_ext' {m n : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A B : Matrix m n ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem adj_intertwine {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (U : G →* Matrix.unitaryGroup (ι) ℂ) (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (ι) (Fin m) ℂ)
    (h : ∀ g, (U g : Matrix (ι) (ι) ℂ) * A = A * (ρ g : Matrix (Fin m) (Fin m) ℂ)) (g : G) :
    Aᴴ * (U g : Matrix (ι) (ι) ℂ) = (ρ g : Matrix (Fin m) (Fin m) ℂ) * Aᴴ := by
  have h1 := congrArg Matrix.conjTranspose (h g⁻¹)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h1
  have e1 : (U g⁻¹ : Matrix (ι) (ι) ℂ)ᴴ = U g := by
    rw [show (U g⁻¹ : Matrix (ι) (ι) ℂ)ᴴ = star (U g⁻¹ : Matrix (ι) (ι) ℂ) from rfl,
      rep_star U g⁻¹, inv_inv]
  have e2 : (ρ g⁻¹ : Matrix (Fin m) (Fin m) ℂ)ᴴ = ρ g := by
    rw [show (ρ g⁻¹ : Matrix (Fin m) (Fin m) ℂ)ᴴ = star (ρ g⁻¹ : Matrix (Fin m) (Fin m) ℂ) from rfl,
      rep_star ρ g⁻¹, inv_inv]
  rw [e1, e2] at h1
  exact h1

theorem restrict_rep {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (U : G →* Matrix.unitaryGroup (ι) ℂ) (X : Matrix (ι) (Fin k) ℂ) (hX : Xᴴ * X = 1)
    (hinv : ∀ g, (U g : Matrix (ι) (ι) ℂ) * X
      = X * (Xᴴ * (U g : Matrix (ι) (ι) ℂ) * X)) :
    ∃ σ : G →* Matrix.unitaryGroup (Fin k) ℂ,
      ∀ g, (σ g : Matrix (Fin k) (Fin k) ℂ) = Xᴴ * (U g : Matrix (ι) (ι) ℂ) * X := by
  have hunit : ∀ g, (Xᴴ * (U g : Matrix (ι) (ι) ℂ) * X) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff']
    set S := Xᴴ * (U g : Matrix (ι) (ι) ℂ) * X with hS
    have h1 : star S * S = (X * S)ᴴ * (X * S) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X S, hX, Matrix.one_mul]
      rfl
    rw [h1, ← hinv g, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (U g : Matrix (ι) (ι) ℂ)ᴴ, rep_star_mul U g, Matrix.one_mul, hX]
  refine ⟨{ toFun := fun g => ⟨_, hunit g⟩, map_one' := ?_, map_mul' := ?_ }, fun g => rfl⟩
  · apply Subtype.ext
    simp [hX]
  · intro g h
    apply Subtype.ext
    show Xᴴ * ((U (g * h) : Matrix (ι) (ι) ℂ)) * X = _
    rw [map_mul]
    show Xᴴ * ((U g : Matrix (ι) (ι) ℂ) * (U h : Matrix (ι) (ι) ℂ)) * X = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv h]
    show _ = (Xᴴ * (U g : Matrix (ι) (ι) ℂ) * X) * (Xᴴ * (U h : Matrix (ι) (ι) ℂ) * X)
    simp only [Matrix.mul_assoc]

theorem sum_opt_sigma {D : Type w} [Fintype D] (dm : Option D → ℕ)
    (f : (Σ α : Option D, Fin (dm α)) → ℂ) :
    ∑ s, f s = ∑ j : Fin (dm none), f ⟨none, j⟩ + ∑ s' : (Σ d : D, Fin (dm (some d))), f ⟨some s'.1, s'.2⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_sigma]

theorem decomp {G : Type u} [Group G] (C : IrrepCatalogue.{u, v} G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : G →* Matrix.unitaryGroup (ι) ℂ)
    (hC : Covers C (fun g => (U g : Matrix (ι) (ι) ℂ))) :
    ∀ (n : ℕ) (W : Submodule ℂ (ι → ℂ)), Module.finrank ℂ W = n →
      (∀ g : G, ∀ v ∈ W, (U g : Matrix (ι) (ι) ℂ) *ᵥ v ∈ W) →
      ∃ (D : Type w) (_ : Fintype D) (_ : DecidableEq D) (chg : D → C.Charge)
        (V : Matrix (ι) (Σ α : D, Fin (C.dim (chg α))) ℂ),
        Vᴴ * V = 1 ∧ (∀ s, (fun i => V i s) ∈ W) ∧ (∀ v ∈ W, V *ᵥ (Vᴴ *ᵥ v) = v) ∧
        ∀ (g : G) (i : ι) (α : D) (j : Fin (C.dim (chg α))),
          ((U g : Matrix (ι) (ι) ℂ) * V) i ⟨α, j⟩ =
            ∑ i' : Fin (C.dim (chg α)), V i ⟨α, i'⟩ * (C.rep (chg α) g : Matrix _ _ ℂ) i' j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hWinv
  by_cases hbot : W = ⊥
  · subst hbot
    refine ⟨PEmpty.{w+1}, inferInstance, inferInstance, fun e => e.elim, Matrix.of fun _ s => s.1.elim,
      ?_, ?_, ?_, ?_⟩
    · ext s; exact s.1.elim
    · intro s; exact s.1.elim
    · intro v hv
      rw [Submodule.mem_bot] at hv
      subst hv
      simp
    · intro g i α; exact α.elim
  -- minimal nonzero invariant subspace
  let S : Set (Submodule ℂ (ι → ℂ)) :=
    {W1 | W1 ≤ W ∧ W1 ≠ ⊥ ∧ ∀ g : G, ∀ v ∈ W1, (U g : Matrix (ι) (ι) ℂ) *ᵥ v ∈ W1}
  obtain ⟨W1, hW1S, hmin⟩ := WellFounded.has_min
    (InvImage.wf (fun W1 : Submodule ℂ (ι → ℂ) => Module.finrank ℂ W1) wellFounded_lt) S
    ⟨W, le_rfl, hbot, hWinv⟩
  obtain ⟨hW1W, hW1bot, hW1inv⟩ := hW1S
  have hmin' : ∀ Z ∈ S, Module.finrank ℂ W1 ≤ Module.finrank ℂ Z := by
    intro Z hZ
    by_contra hlt
    exact hmin Z hZ (not_le.mp hlt)
  obtain ⟨k, X, hXX, hXmem, hXproj⟩ := isoX W1
  have hinvX : ∀ g, (U g : Matrix (ι) (ι) ℂ) * X
      = X * (Xᴴ * (U g : Matrix (ι) (ι) ℂ) * X) := by
    intro g
    apply mat_ext'
    intro c
    have h := hXproj ((U g : Matrix (ι) (ι) ℂ) *ᵥ (X *ᵥ c)) (hW1inv g _ (hXmem c))
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact h.symm
  obtain ⟨σ, hσ⟩ := restrict_rep U X hXX hinvX
  have hσint : ∀ g, (U g : Matrix (ι) (ι) ℂ) * X = X * (σ g : Matrix (Fin k) (Fin k) ℂ) := by
    intro g; rw [hσ g]; exact hinvX g
  -- X injective
  have hXinj : ∀ c, Xᴴ *ᵥ (X *ᵥ c) = c := by
    intro c; rw [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
  obtain ⟨w0, hw0, hw0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW1bot
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      subst h
      apply hw0ne
      rw [← hXproj w0 hw0]
      ext i
      simp [Matrix.mulVec, dotProduct]
    · exact h
  have hσirr : IsIrrep σ := by
    refine ⟨hk, ?_⟩
    intro Z hZ
    let Z' : Submodule ℂ (ι → ℂ) := Z.map (Matrix.mulVecLin X)
    have hZ'W1 : Z' ≤ W1 := by
      rintro _ ⟨z, _, rfl⟩
      exact hXmem z
    have hZ'inv : ∀ g : G, ∀ v ∈ Z', (U g : Matrix (ι) (ι) ℂ) *ᵥ v ∈ Z' := by
      rintro g _ ⟨z, hz, rfl⟩
      refine ⟨(σ g : Matrix (Fin k) (Fin k) ℂ) *ᵥ z, hZ g z hz, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [hσint g]
    by_cases hZ'bot : Z' = ⊥
    · left
      rw [Submodule.eq_bot_iff]
      intro z hz
      have : X *ᵥ z ∈ Z' := ⟨z, hz, rfl⟩
      rw [hZ'bot, Submodule.mem_bot] at this
      rw [← hXinj z, this]; simp
    · right
      have hZ'S : Z' ∈ S := ⟨hZ'W1.trans hW1W, hZ'bot, hZ'inv⟩
      have heq : Z' = W1 := Submodule.eq_of_le_of_finrank_le hZ'W1 (hmin' Z' hZ'S)
      rw [eq_top_iff]
      intro v _
      have : X *ᵥ v ∈ Z' := by rw [heq]; exact hXmem v
      obtain ⟨z, hz, hzv⟩ := this
      have hzv' : X *ᵥ z = X *ᵥ v := hzv
      have := congrArg (fun y => Xᴴ *ᵥ y) hzv'
      simp only [hXinj] at this
      rw [← this]; exact hz
  have hXne : X ≠ 0 := by
    intro h0
    have := congrFun (congrFun hXX ⟨0, hk⟩) ⟨0, hk⟩
    rw [h0] at this
    simp at this
  obtain ⟨a, haeq⟩ := hC k σ hσirr ⟨X, hXne, hσint⟩
  obtain ⟨T0, hT0a, hT0b, hT0int⟩ := unitary_equiv σ (C.rep a) (C.irrep a) haeq
  set V1 : Matrix (ι) (Fin (C.dim a)) ℂ := X * T0 with hV1
  have hV1V1 : V1ᴴ * V1 = 1 := by
    rw [hV1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hXX, Matrix.one_mul, hT0a]
  have hV1col : ∀ j, (fun i => V1 i j) ∈ W1 := by
    intro j
    have : (fun i => V1 i j) = X *ᵥ (fun l => T0 l j) := by
      ext i; simp [hV1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]; exact hXmem _
  have hV1proj : ∀ v ∈ W1, V1 *ᵥ (V1ᴴ *ᵥ v) = v := by
    intro v hv
    rw [Matrix.mulVec_mulVec, hV1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T0,
      hT0b, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    exact hXproj v hv
  have hV1int : ∀ g, (U g : Matrix (ι) (ι) ℂ) * V1
      = V1 * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) := by
    intro g
    rw [hV1, ← Matrix.mul_assoc, hσint g, Matrix.mul_assoc, hT0int g, Matrix.mul_assoc]
  have hV1adj := adj_intertwine U (C.rep a) V1 hV1int
  -- the complement inside W
  let W' : Submodule ℂ (ι → ℂ) := W ⊓ LinearMap.ker (Matrix.mulVecLin V1ᴴ)
  have hW'mem : ∀ v, v ∈ W' ↔ v ∈ W ∧ V1ᴴ *ᵥ v = 0 := by
    intro v; simp [W']
  have hW'inv : ∀ g : G, ∀ v ∈ W', (U g : Matrix (ι) (ι) ℂ) *ᵥ v ∈ W' := by
    intro g v hv
    rw [hW'mem] at hv ⊢
    refine ⟨hWinv g v hv.1, ?_⟩
    rw [Matrix.mulVec_mulVec, hV1adj g, ← Matrix.mulVec_mulVec, hv.2, Matrix.mulVec_zero]
  have hlt : W' < W := by
    refine lt_of_le_of_ne (fun v hv => ((hW'mem v).mp hv).1) ?_
    intro heq
    have : w0 ∈ W' := by rw [heq]; exact hW1W hw0
    rw [hW'mem] at this
    apply hw0ne
    rw [← hV1proj w0 hw0, this.2, Matrix.mulVec_zero]
  have hfr : Module.finrank ℂ W' < n := by
    rw [← hn]; exact Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨D', hF, hD, chg', V', hV'V', hV'col, hV'proj, hV'int⟩ := ih _ hfr W' rfl hW'inv
  have hV1V' : ∀ j (s : Σ d : D', Fin (C.dim (chg' d))), (V1ᴴ * V') j s = 0 := by
    intro j s
    have := ((hW'mem _).mp (hV'col s)).2
    have h2 := congrFun this j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h2
  let chg : Option D' → C.Charge := fun o => match o with | none => a | some d => chg' d
  let V : Matrix (ι) (Σ α : Option D', Fin (C.dim (chg α))) ℂ :=
    Matrix.of fun i s => match s with
      | ⟨none, j⟩ => V1 i j
      | ⟨some d, j⟩ => V' i ⟨d, j⟩
  have hV1V'0 : V1ᴴ * V' = 0 := by
    ext j s; exact hV1V' j s
  have hV'V1 : V'ᴴ * V1 = 0 := by
    have := congrArg Matrix.conjTranspose hV1V'0
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
    simpa using this
  have hV1mem : ∀ c, V1 *ᵥ c ∈ W1 := by
    intro c
    rw [hV1, ← Matrix.mulVec_mulVec]; exact hXmem _
  refine ⟨Option D', inferInstance, inferInstance, chg, V, ?_, ?_, ?_, ?_⟩
  · ext ⟨α, j⟩ ⟨β, j'⟩
    rcases α with _ | d <;> rcases β with _ | d'
    · have h1 : (Vᴴ * V) ⟨none, j⟩ ⟨none, j'⟩ = (V1ᴴ * V1) j j' := rfl
      rw [h1, hV1V1]
      simp [Matrix.one_apply]
    · have h1 : (Vᴴ * V) ⟨none, j⟩ ⟨some d', j'⟩ = (V1ᴴ * V') j ⟨d', j'⟩ := rfl
      rw [h1, hV1V']
      simp [Matrix.one_apply]
    · have h1 : (Vᴴ * V) ⟨some d, j⟩ ⟨none, j'⟩ = (V'ᴴ * V1) ⟨d, j⟩ j' := rfl
      rw [h1, hV'V1]
      simp [Matrix.one_apply]
    · have h1 : (Vᴴ * V) ⟨some d, j⟩ ⟨some d', j'⟩ = (V'ᴴ * V') ⟨d, j⟩ ⟨d', j'⟩ := rfl
      rw [h1, hV'V']
      by_cases hd : d = d'
      · subst hd
        simp [Matrix.one_apply, Sigma.mk.injEq]
      · simp [Matrix.one_apply, Sigma.mk.injEq, hd]
  · rintro ⟨_ | d, j⟩
    · exact hW1W (hV1col j)
    · exact ((hW'mem _).mp (hV'col ⟨d, j⟩)).1
  · intro v hv
    have hsplit : V *ᵥ (Vᴴ *ᵥ v) = V1 *ᵥ (V1ᴴ *ᵥ v) + V' *ᵥ (V'ᴴ *ᵥ v) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.add_apply]
      exact sum_opt_sigma (fun o => C.dim (chg o))
        (fun s => V i s * ∑ l, star (V l s) * v l)
    have hv1W1 : V1 *ᵥ (V1ᴴ *ᵥ v) ∈ W1 := hV1mem _
    have hdiff : v - V1 *ᵥ (V1ᴴ *ᵥ v) ∈ W' := by
      rw [hW'mem]
      refine ⟨Submodule.sub_mem _ hv (hW1W hv1W1), ?_⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hV1V1, Matrix.one_mulVec, sub_self]
    have h1 := hV'proj _ hdiff
    have h2 : V'ᴴ *ᵥ (V1 *ᵥ (V1ᴴ *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_mulVec, hV'V1, Matrix.zero_mulVec]
    rw [Matrix.mulVec_sub, h2, sub_zero] at h1
    rw [hsplit, h1]
    abel
  · intro g i α j
    rcases α with _ | d
    · exact (congrFun (congrFun (hV1int g) i) j).trans (Matrix.mul_apply ..)
    · exact hV'int g i d j

theorem kron_rep {G : Type*} [Group G] {p q : ℕ} (ρa : G →* Matrix.unitaryGroup (Fin p) ℂ)
    (ρb : G →* Matrix.unitaryGroup (Fin q) ℂ) :
    ∃ K : G →* Matrix.unitaryGroup (Fin p × Fin q) ℂ,
      ∀ g, (K g : Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ)
        = (ρa g : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (ρb g : Matrix (Fin q) (Fin q) ℂ) := by
  have hmem : ∀ g, ((ρa g : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (ρb g : Matrix (Fin q) (Fin q) ℂ))
      ∈ Matrix.unitaryGroup (Fin p × Fin q) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff']
    show (_ ⊗ₖ _)ᴴ * (_ ⊗ₖ _) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rep_star_mul ρa g,
      rep_star_mul ρb g, Matrix.one_kronecker_one]
  refine ⟨{ toFun := fun g => ⟨_, hmem g⟩, map_one' := ?_, map_mul' := ?_ }, fun g => rfl⟩
  · apply Subtype.ext
    show (ρa 1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (ρb 1 : Matrix (Fin q) (Fin q) ℂ) = 1
    rw [map_one, map_one]
    exact Matrix.one_kronecker_one
  · intro g h
    apply Subtype.ext
    show (ρa (g * h) : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (ρb (g * h) : Matrix (Fin q) (Fin q) ℂ) = _
    rw [map_mul, map_mul]
    exact Matrix.mul_kronecker_mul _ _ _ _

theorem conj_rep {G : Type*} [Group G] {p : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin p) ℂ) :
    ∃ K : G →* Matrix.unitaryGroup (Fin p) ℂ,
      ∀ g, (K g : Matrix (Fin p) (Fin p) ℂ) = (ρ g : Matrix (Fin p) (Fin p) ℂ).map star := by
  have hmem : ∀ g, ((ρ g : Matrix (Fin p) (Fin p) ℂ).map star) ∈ Matrix.unitaryGroup (Fin p) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff']
    have h : star ((ρ g : Matrix (Fin p) (Fin p) ℂ).map star) * ((ρ g : Matrix (Fin p) (Fin p) ℂ).map star)
        = ((ρ g : Matrix (Fin p) (Fin p) ℂ)ᴴ * (ρ g : Matrix (Fin p) (Fin p) ℂ))ᵀ := by
      rw [Matrix.transpose_mul]
      congr 1
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [h, rep_star_mul ρ g, Matrix.transpose_one]
  refine ⟨{ toFun := fun g => ⟨_, hmem g⟩, map_one' := ?_, map_mul' := ?_ }, fun g => rfl⟩
  · apply Subtype.ext
    show (ρ 1 : Matrix (Fin p) (Fin p) ℂ).map star = 1
    rw [map_one]
    exact Matrix.map_one star (star_zero _) (star_one _)
  · intro g h
    apply Subtype.ext
    show (ρ (g * h) : Matrix (Fin p) (Fin p) ℂ).map star = _
    rw [map_mul]
    exact (starRingEnd ℂ).mapMatrix.map_mul _ _

theorem conj_irrep {G : Type*} [Group G] {p : ℕ} (ρ K : G →* Matrix.unitaryGroup (Fin p) ℂ)
    (hK : ∀ g, (K g : Matrix (Fin p) (Fin p) ℂ) = (ρ g : Matrix (Fin p) (Fin p) ℂ).map star)
    (hρ : IsIrrep ρ) : IsIrrep K := by
  refine ⟨hρ.1, ?_⟩
  intro W hW
  let Wb : Submodule ℂ (Fin p → ℂ) :=
    { carrier := {v | (fun i => star (v i)) ∈ W}
      add_mem' := by
        intro a b ha hb
        have h1 : (fun i => star ((a + b) i)) = (fun i => star (a i)) + fun i => star (b i) := by
          ext i; simp
        show (fun i => star ((a + b) i)) ∈ W
        rw [h1]; exact W.add_mem ha hb
      zero_mem' := by
        have h1 : (fun i => star ((0 : Fin p → ℂ) i)) = 0 := by ext i; simp
        show (fun i => star ((0 : Fin p → ℂ) i)) ∈ W
        rw [h1]; exact W.zero_mem
      smul_mem' := by
        intro c v hv
        have h1 : (fun i => star ((c • v) i)) = star c • fun i => star (v i) := by
          ext i; simp
        show (fun i => star ((c • v) i)) ∈ W
        rw [h1]; exact W.smul_mem _ hv }
  have hWb : ∀ v, v ∈ Wb ↔ (fun i => star (v i)) ∈ W := fun v => Iff.rfl
  have hinv : ∀ g : G, ∀ v ∈ Wb, (ρ g : Matrix (Fin p) (Fin p) ℂ) *ᵥ v ∈ Wb := by
    intro g v hv
    rw [hWb] at hv ⊢
    have := hW g _ hv
    rw [hK g] at this
    convert this using 1
    ext i
    simp [Matrix.mulVec, dotProduct]
  rcases hρ.2 Wb hinv with h | h
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    have : (fun i => star (w i)) ∈ Wb := by
      rw [hWb]; simpa using hw
    rw [h, Submodule.mem_bot] at this
    ext i
    have := congrFun this i
    simpa using this
  · right
    rw [eq_top_iff]
    intro w _
    have : (fun i => star (w i)) ∈ Wb := by rw [h]; exact Submodule.mem_top
    rw [hWb] at this
    simpa using this

theorem solution {G : Type u} [Group G] (C : IrrepCatalogue.{u, v} G) (h0 : ∃ z : C.Charge, ∃ hz : C.dim z = 1, ∀ g : G, (C.rep z g : Matrix (Fin (C.dim z)) (Fin (C.dim z)) ℂ) = 1) (hprod : ∀ a b : C.Charge, Covers C (fun g : G => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ (C.rep b g : Matrix (Fin (C.dim b)) (Fin (C.dim b)) ℂ))) (hconj : ∀ a : C.Charge, Covers C (fun g : G => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star)) : (∃ F : FusionData.{u, v} G, F.toIrrepCatalogue = C) ∧ Nonempty (ConjData C) := by
  refine ⟨?_, ?_⟩
  · have key2 : ∀ a b : C.Charge, ∃ (D : Type v) (_ : Fintype D) (_ : DecidableEq D) (chg : D → C.Charge)
        (V : Matrix (Fin (C.dim a) × Fin (C.dim b)) (Σ α : D, Fin (C.dim (chg α))) ℂ),
        Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        ∀ (g : G) (i : Fin (C.dim a) × Fin (C.dim b)) (α : D) (j : Fin (C.dim (chg α))),
          (((C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ
            (C.rep b g : Matrix (Fin (C.dim b)) (Fin (C.dim b)) ℂ)) * V) i ⟨α, j⟩ =
            ∑ i' : Fin (C.dim (chg α)), V i ⟨α, i'⟩ * (C.rep (chg α) g : Matrix _ _ ℂ) i' j := by
      intro a b
      obtain ⟨K, hK⟩ := kron_rep (C.rep a) (C.rep b)
      have hC' : Covers C (fun g => (K g : Matrix (Fin (C.dim a) × Fin (C.dim b)) (Fin (C.dim a) × Fin (C.dim b)) ℂ)) := by
        have : (fun g => (K g : Matrix (Fin (C.dim a) × Fin (C.dim b)) (Fin (C.dim a) × Fin (C.dim b)) ℂ))
            = fun g => (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ
              (C.rep b g : Matrix (Fin (C.dim b)) (Fin (C.dim b)) ℂ) := funext hK
        rw [this]; exact hprod a b
      obtain ⟨D, hF, hD, chg, V, h1, hcol, hproj, hint⟩ :=
        decomp.{u, v, v} C K hC' _ ⊤ rfl (fun _ _ _ => Submodule.mem_top)
      refine ⟨D, hF, hD, chg, V, h1, ?_, ?_⟩
      · apply mat_ext'
        intro v
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        exact hproj v Submodule.mem_top
      · intro g i α j
        rw [← hK g]
        exact hint g i α j
    choose Dab hFin hDec chg V hVV hVV' hint using key2
    obtain ⟨z, hz, hzrep⟩ := h0
    refine ⟨{ toIrrepCatalogue := C
              unit := z
              dim_unit := hz
              rep_unit := hzrep
              Chan := Dab
              chanFintype := hFin
              chanDecEq := hDec
              out := fun {a b} κ => chg a b κ
              iso := fun {a b} κ => Matrix.of fun m j => V a b m ⟨κ, j⟩
              iso_intertwine := ?_
              iso_isometry := ?_
              iso_orthogonal := ?_
              iso_complete := ?_ }, rfl⟩
    · intro a b κ g
      ext m j
      have := hint a b g m κ j
      simpa [Matrix.mul_apply] using this
    · intro a b κ
      ext j j'
      have := congrFun (congrFun (hVV a b) ⟨κ, j⟩) ⟨κ, j'⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, Sigma.mk.injEq] using this
    · intro a b κ κ' hne
      ext j j'
      have := congrFun (congrFun (hVV a b) ⟨κ, j⟩) ⟨κ', j'⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, Sigma.mk.injEq, hne] using this
    · intro a b
      ext m m'
      have := congrFun (congrFun (hVV' a b) m) m'
      rw [Matrix.mul_apply, Fintype.sum_sigma] at this
      rw [Matrix.sum_apply]
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have key : ∀ a : C.Charge, ∃ (b : C.Charge) (T0 : Matrix (Fin (C.dim a)) (Fin (C.dim b)) ℂ),
        T0ᴴ * T0 = 1 ∧ T0 * T0ᴴ = 1 ∧
        ∀ g, T0ᴴ * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star
          = (C.rep b g : Matrix (Fin (C.dim b)) (Fin (C.dim b)) ℂ) * T0ᴴ := by
      intro a
      obtain ⟨K, hK⟩ := conj_rep (C.rep a)
      have hirr := conj_irrep (C.rep a) K hK (C.irrep a)
      have hd : 0 < C.dim a := (C.irrep a).1
      have : Nonempty (Fin (C.dim a)) := ⟨⟨0, hd⟩⟩
      obtain ⟨b, hb⟩ := hconj a (C.dim a) K hirr ⟨1, one_ne_zero, by
        intro g; rw [hK g]; simp⟩
      obtain ⟨T0, h1, h2, h3⟩ := unitary_equiv K (C.rep b) (C.irrep b) hb
      refine ⟨b, T0, h1, h2, ?_⟩
      intro g
      have := adj_intertwine K (C.rep b) T0 h3 g
      rw [hK g] at this
      exact this
    choose cj T0 h1 h2 h3 using key
    exact ⟨{ conj := cj
             J := fun a => (T0 a)ᴴ
             J_unitary := fun a => by
               refine ⟨?_, ?_⟩
               · rw [Matrix.conjTranspose_conjTranspose]; exact h1 a
               · rw [Matrix.conjTranspose_conjTranspose]; exact h2 a
             J_intertwine := h3 }⟩
