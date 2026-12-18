-- Prove2me | solution 1 for RealTsirelson.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:56:56.15677+00:00
-- url     : https://prove2.me/submissions/39d2c0cb-c43a-4edf-ac94-67d224e69ae8

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson
namespace T7

open Matrix

variable {d : ℕ}

/-- The multiplication map `a ⊗ b ↦ a b` on `M_d ⊗ M_d`. -/
def mm (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i l => ∑ j, X (i, j) (j, l)

lemma mm_add (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : mm (X + Y) = mm X + mm Y := by
  ext i l; simp [mm, Finset.sum_add_distrib]

lemma mm_smul (c : ℂ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : mm (c • X) = c • mm X := by
  ext i l; simp [mm, Finset.mul_sum]

lemma mm_rsmul (c : ℝ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : mm (c • X) = c • mm X := by
  ext i l; simp [mm, Finset.smul_sum]

lemma mm_zero : mm (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 0 := by
  ext i l; simp [mm]

lemma mm_kron (A B : Matrix (Fin d) (Fin d) ℂ) : mm (A ⊗ₖ B) = A * B := by
  ext i l; simp [mm, Matrix.mul_apply, Matrix.kroneckerMap_apply]

variable (S : Set (Matrix (Fin d) (Fin d) ℂ))

/-- Alice's algebra: the commutant of Bob's operators. -/
def Aal : Subalgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := Subalgebra.centralizer ℂ S
/-- Bob's algebra: the commutant of Alice's algebra. -/
def Bal : Subalgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := Subalgebra.centralizer ℂ (Aal S : Set _)

lemma comm_AB {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ Aal S) (hB : B ∈ Bal S) : A * B = B * A :=
  (Subalgebra.mem_centralizer_iff ℂ).mp hB A hA

def Gen : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  {X | ∃ A ∈ Aal S, ∃ B ∈ Bal S, X = A ⊗ₖ B}

def Bsp : Submodule ℂ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := Submodule.span ℂ (Gen S)

lemma gen_mul {X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X ∈ Gen S) (hY : Y ∈ Gen S) :
    X * Y ∈ Gen S := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  obtain ⟨A', hA', B', hB', rfl⟩ := hY
  exact ⟨A * A', Subalgebra.mul_mem _ hA hA', B * B', Subalgebra.mul_mem _ hB hB',
    (Matrix.mul_kronecker_mul _ _ _ _).symm⟩

lemma mm_gen_mul {X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X ∈ Gen S) (hY : Y ∈ Gen S) :
    mm (X * Y) = mm X * mm Y := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  obtain ⟨A', hA', B', hB', rfl⟩ := hY
  rw [← Matrix.mul_kronecker_mul, mm_kron, mm_kron, mm_kron]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A' B B', comm_AB S hA' hB, Matrix.mul_assoc]

lemma Bsp_mul {X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X ∈ Bsp S) (hY : Y ∈ Bsp S) :
    X * Y ∈ Bsp S ∧ mm (X * Y) = mm X * mm Y := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    induction hY using Submodule.span_induction with
    | mem y hy => exact ⟨Submodule.subset_span (gen_mul S hx hy), mm_gen_mul S hx hy⟩
    | zero => simp [mm_zero]
    | add y z _ _ h1 h2 =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_add]; exact Submodule.add_mem _ h1.1 h2.1
      · rw [Matrix.mul_add, mm_add, mm_add, h1.2, h2.2, Matrix.mul_add]
    | smul c y _ h =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h.1
      · rw [Matrix.mul_smul, mm_smul, mm_smul, h.2, Matrix.mul_smul]
  | zero => simp [mm_zero]
  | add x z _ _ h1 h2 =>
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_mul]; exact Submodule.add_mem _ h1.1 h2.1
    · rw [Matrix.add_mul, mm_add, mm_add, h1.2, h2.2, Matrix.add_mul]
  | smul c x _ h =>
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h.1
    · rw [Matrix.smul_mul, mm_smul, mm_smul, h.2, Matrix.smul_mul]

lemma one_mem_Bsp : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ∈ Bsp S := by
  rw [← Matrix.one_kronecker_one]
  exact Submodule.subset_span ⟨1, Subalgebra.one_mem _, 1, Subalgebra.one_mem _, rfl⟩

lemma mm_one : mm (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  rw [← Matrix.one_kronecker_one, mm_kron, Matrix.mul_one]

/-- `span Gen` as a subalgebra. -/
def Balg : Subalgebra ℂ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  (Bsp S).toSubalgebra (one_mem_Bsp S) (fun _ _ hx hy => (Bsp_mul S hx hy).1)

section star
variable (hS : ∀ G ∈ S, Gᴴ = G)
include hS

lemma Aal_star {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ Aal S) : Aᴴ ∈ Aal S := by
  rw [Aal, Subalgebra.mem_centralizer_iff] at hA ⊢
  intro G hG
  have h1 : (G * A)ᴴ = (A * G)ᴴ := by rw [hA G hG]
  rw [conjTranspose_mul, conjTranspose_mul, hS G hG] at h1
  exact h1.symm

lemma Bal_star {B : Matrix (Fin d) (Fin d) ℂ} (hB : B ∈ Bal S) : Bᴴ ∈ Bal S := by
  rw [Bal, Subalgebra.mem_centralizer_iff] at hB ⊢
  intro A hA
  have h0 := hB Aᴴ (Aal_star S hS hA)
  have h1 : (Aᴴ * B)ᴴ = (B * Aᴴ)ᴴ := by rw [h0]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h1
  exact h1.symm

lemma Bsp_star {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X ∈ Bsp S) :
    Xᴴ ∈ Bsp S ∧ mm Xᴴ = (mm X)ᴴ := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    refine ⟨Submodule.subset_span ⟨Aᴴ, Aal_star S hS hA, Bᴴ, Bal_star S hS hB,
      conjTranspose_kronecker _ _⟩, ?_⟩
    rw [conjTranspose_kronecker, mm_kron, mm_kron, conjTranspose_mul]
    exact comm_AB S (Aal_star S hS hA) (Bal_star S hS hB)
  | zero => simp [mm_zero]
  | add x z _ _ h1 h2 =>
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_add]; exact Submodule.add_mem _ h1.1 h2.1
    · rw [conjTranspose_add, mm_add, mm_add, h1.2, h2.2, conjTranspose_add]
  | smul c x _ h =>
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ h.1
    · rw [conjTranspose_smul, mm_smul, mm_smul, h.2, conjTranspose_smul]

lemma sqrt_mem {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X ∈ Bsp S) (hpsd : X.PosSemidef) :
    cfc Real.sqrt X ∈ Bsp S := by
  have hH : X.IsHermitian := hpsd.1
  set s : Finset ℝ := Finset.univ.image hH.eigenvalues with hs
  set q : Polynomial ℝ := Lagrange.interpolate s id Real.sqrt with hq
  have hspec : ∀ x ∈ spectrum ℝ X, x ∈ s := by
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h1 : cfc Real.sqrt X = cfc (fun x => q.eval x) X := by
    apply cfc_congr
    intro x hx
    have := Lagrange.eval_interpolate_at_node (s := s) (v := id) Real.sqrt (Set.injOn_id _) (hspec x hx)
    simpa [hq] using this.symm
  rw [h1, cfc_polynomial q X]
  have hX' : X ∈ (Balg S).restrictScalars ℝ := hX
  have hle := Algebra.adjoin_le (R := ℝ) (s := {X}) (Set.singleton_subset_iff.mpr hX')
  exact hle (Polynomial.aeval_mem_adjoin_singleton ℝ X)

lemma mm_psd {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X ∈ Bsp S) (hpsd : X.PosSemidef) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ, mm X = Wᴴ * W := by
  have hH : X.IsHermitian := hpsd.1
  have hnn : ∀ x ∈ spectrum ℝ X, 0 ≤ x := by
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hpsd.eigenvalues_nonneg i
  set Y := cfc Real.sqrt X with hY
  have hYmem : Y ∈ Bsp S := sqrt_mem S hS hX hpsd
  have hYY : Y * Y = X := by
    rw [hY, ← cfc_mul Real.sqrt Real.sqrt X]
    have : cfc (fun x => Real.sqrt x * Real.sqrt x) X = cfc (fun x : ℝ => x) X :=
      cfc_congr (fun x hx => Real.mul_self_sqrt (hnn x hx))
    rw [this, cfc_id' ℝ X]
  have hYh : Yᴴ = Y := by
    have h := (cfc_predicate Real.sqrt X : IsSelfAdjoint (cfc Real.sqrt X))
    rw [← hY] at h
    exact h
  refine ⟨mm Y, ?_⟩
  have e : (mm Y)ᴴ = mm Y := by rw [← (Bsp_star S hS hYmem).2, hYh]
  rw [← hYY, (Bsp_mul S hYmem hYmem).2, e]

end star

lemma shift_psd {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ((∑ i, |hH.eigenvalues i| : ℝ) • (1 : Matrix n n ℂ) + H).PosSemidef := by
  set c : ℝ := ∑ i, |hH.eigenvalues i| with hc
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * Uᴴ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rw [Matrix.star_eq_conjTranspose] at this
    exact this
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at this
    exact this
  have e : c • (1 : Matrix n n ℂ) + H =
      U * diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hd : diagonal (fun i => ((c + hH.eigenvalues i : ℝ) : ℂ)) =
        (c : ℂ) • (1 : Matrix n n ℂ) + diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU,
      ← hspec, ← Complex.coe_smul]
  rw [e]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  have h1 : |hH.eigenvalues i| ≤ c :=
    Finset.single_le_sum (f := fun i => |hH.eigenvalues i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : 0 ≤ c + hH.eigenvalues i := by linarith [neg_abs_le (hH.eigenvalues i)]
  simp only [Pi.zero_apply]
  exact_mod_cast h2

lemma re_trace_conj {n : Type*} [Fintype n] (ρ Z : Matrix n n ℂ) (hρ : ρᴴ = ρ) :
    (ρ * Zᴴ).trace.re = (ρ * Z).trace.re := by
  have h1 : (ρ * Zᴴ).trace = star ((ρ * Z).trace) := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ, Matrix.trace_mul_comm]
  rw [h1]
  simp

/-- the extension step: a commuting model yields a state on the tensor product -/
theorem extend_state (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : RealQT.IsDensity ρ)
    (hS : ∀ G ∈ S, Gᴴ = G) :
    ∃ σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, RealQT.IsDensity σ ∧
      ∀ X ∈ Bsp S, Xᴴ = X → (σ * X).trace.re = (ρ * mm X).trace.re := by
  have hρh : ρᴴ = ρ := hρ.1.1
  -- the cone of matrices with positive semidefinite Hermitian part
  let cone : PointedCone ℝ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
    { carrier := {X | (X + Xᴴ).PosSemidef}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        have : a + b + (a + b)ᴴ = (a + aᴴ) + (b + bᴴ) := by rw [conjTranspose_add]; abel
        rw [this]; exact ha.add hb
      zero_mem' := by simp [PosSemidef.zero]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have : c • x + (c • x)ᴴ = ((c : ℝ) : ℂ) • (x + xᴴ) := by
          rw [show (c • x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = (c : ℝ) • x from rfl,
            conjTranspose_smul, star_trivial, smul_add, Complex.coe_smul, Complex.coe_smul]
        rw [this]
        exact hx.smul (by exact_mod_cast c.2) }
  have hmem_cone : ∀ X, X ∈ cone ↔ (X + Xᴴ).PosSemidef := fun X => Iff.rfl
  let D : Submodule ℝ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := (Bsp S).restrictScalars ℝ
  let fD : D →ₗ[ℝ] ℝ :=
    { toFun := fun X => (ρ * mm (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).trace.re
      map_add' := by
        intro X Y
        simp [mm_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := by
        intro c X
        simp [mm_rsmul, Matrix.trace_smul] }
  let f : (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) →ₗ.[ℝ] ℝ := ⟨D, fD⟩
  have hnonneg : ∀ x : f.domain, (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ∈ cone → 0 ≤ f x := by
    intro x hx
    rw [hmem_cone] at hx
    have hxB : (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ∈ Bsp S := x.2
    have hsB : (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (x : Matrix _ _ ℂ)ᴴ ∈ Bsp S :=
      Submodule.add_mem _ hxB (Bsp_star S hS hxB).1
    obtain ⟨W, hW⟩ := mm_psd S hS hsB hx
    have h1 : (ρ * mm ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
        (x : Matrix _ _ ℂ)ᴴ)).trace.re = 2 * f x := by
      rw [mm_add, (Bsp_star S hS hxB).2, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        re_trace_conj _ _ hρh]
      show _ = 2 * (ρ * mm (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).trace.re
      ring
    have h2 : 0 ≤ (ρ * (Wᴴ * W)).trace.re := by
      have : (ρ * (Wᴴ * W)).trace = (W * ρ * Wᴴ).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [this]
      have hp := (hρ.1.mul_mul_conjTranspose_same W).trace_nonneg
      exact (Complex.le_def.mp hp).1
    rw [hW] at h1
    linarith
  have hdense : ∀ y, ∃ x : f.domain, (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y ∈ cone := by
    intro y
    have hH : (y + yᴴ).IsHermitian := by
      unfold Matrix.IsHermitian; rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    set c : ℝ := ∑ i, |hH.eigenvalues i| with hc
    refine ⟨⟨(c / 2) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ), ?_⟩, ?_⟩
    · exact Submodule.smul_mem _ _ (one_mem_Bsp S)
    · rw [hmem_cone]
      have : (c / 2) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y +
          ((c / 2) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y)ᴴ = c • 1 + (y + yᴴ) := by
        rw [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one]
        rw [show c • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = (c / 2) • 1 + (c / 2) • 1 by
          rw [← add_smul]; ring_nf]
        abel
      rw [this]
      exact shift_psd _ hH
  obtain ⟨g, hgf, hg⟩ := riesz_extension cone f hnonneg hdense
  have gZ : ∀ Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, Z + Zᴴ = 0 → g Z = 0 := by
    intro Z hZ
    have h1 : 0 ≤ g Z := hg Z (by rw [hmem_cone, hZ]; exact PosSemidef.zero)
    have h2 : 0 ≤ g (-Z) := hg (-Z) (by
      rw [hmem_cone, conjTranspose_neg, ← neg_add, hZ, neg_zero]; exact PosSemidef.zero)
    rw [map_neg] at h2
    linarith
  have gP : ∀ P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, P.PosSemidef → 0 ≤ g P := by
    intro P hP
    apply hg P
    rw [hmem_cone, hP.1.eq]
    exact hP.add hP
  have g_conj : ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, g Xᴴ = g X := by
    intro X
    have : g (X - Xᴴ) = 0 := gZ _ (by rw [conjTranspose_sub, conjTranspose_conjTranspose]; abel)
    rw [map_sub] at this; linarith
  let G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ → ℂ :=
    fun X => (g X : ℂ) - Complex.I * (g (Complex.I • X) : ℂ)
  have G_add : ∀ X Y, G (X + Y) = G X + G Y := by
    intro X Y; simp only [G, smul_add, map_add, Complex.ofReal_add]; ring
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have G_I : ∀ X, G (Complex.I • X) = Complex.I * G X := by
    intro X
    simp only [G, smul_smul, hI2, neg_one_smul, map_neg, Complex.ofReal_neg]
    linear_combination (g (Complex.I • X) : ℂ) * hI2
  have G_real : ∀ (r : ℝ) X, G (r • X) = r * G X := by
    intro r X
    simp only [G]
    rw [smul_comm Complex.I r X, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have G_smul : ∀ (c : ℂ) X, G (c • X) = c * G X := by
    intro c X
    have hc : c • X = (c.re : ℝ) • X + (c.im : ℝ) • (Complex.I • X) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [hc, G_add, G_real, G_real, G_I]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  let Gl : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := G
      map_add' := G_add
      map_smul' := fun c X => by rw [G_smul]; rfl }
  have G_herm : ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, Xᴴ = X → Gl X = g X := by
    intro X hX
    have : g (Complex.I • X) = 0 := gZ _ (by
      rw [conjTranspose_smul, hX, Complex.star_def, Complex.conj_I, neg_smul, add_neg_cancel])
    show (g X : ℂ) - Complex.I * (g (Complex.I • X) : ℂ) = g X
    rw [this]; simp
  have G_star : ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, Gl Xᴴ = star (Gl X) := by
    intro X
    have h1 : g (Complex.I • Xᴴ) = - g (Complex.I • X) := by
      have : Complex.I • Xᴴ = -(Complex.I • X)ᴴ := by
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
      rw [this, map_neg, g_conj]
    show (g Xᴴ : ℂ) - Complex.I * (g (Complex.I • Xᴴ) : ℂ) =
      star ((g X : ℂ) - Complex.I * (g (Complex.I • X) : ℂ))
    rw [g_conj, h1]
    simp [Complex.ext_iff]
  let σ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.of fun a b => Gl (Matrix.single b a 1)
  have htr : ∀ X, (σ * X).trace = Gl X := by
    intro X
    have hX : X = ∑ i, ∑ j, (X i j) • Matrix.single i j (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp [Matrix.smul_single]
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, σ,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hσh : σᴴ = σ := by
    ext a b
    simp only [σ, conjTranspose_apply, Matrix.of_apply]
    rw [← G_star, conjTranspose_single, star_one]
  have hσpsd : σ.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hσh (fun v => ?_)
    have e : star v ⬝ᵥ (σ *ᵥ v) = (σ * vecMulVec v (star v)).trace := by
      simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
        Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    rw [e, htr, G_herm _ (by rw [conjTranspose_vecMulVec, star_star])]
    exact_mod_cast gP _ (posSemidef_vecMulVec_self_star v)
  have hσtr : σ.trace = 1 := by
    have := htr 1
    rw [Matrix.mul_one] at this
    rw [this, G_herm 1 conjTranspose_one]
    have h1 : g 1 = f ⟨1, one_mem_Bsp S⟩ := hgf ⟨1, one_mem_Bsp S⟩
    rw [h1]
    show (((ρ * mm (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).trace.re : ℝ) : ℂ) = 1
    rw [mm_one, Matrix.mul_one, hρ.2]
    simp
  refine ⟨σ, ⟨hσpsd, hσtr⟩, fun X hX hXh => ?_⟩
  rw [htr, G_herm X hXh]
  simp only [Complex.ofReal_re]
  exact hgf ⟨X, hX⟩

lemma trace_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix m m ℂ) :
    (M.submatrix e.symm e.symm).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma sum_kron_one {α n m : Type*} [Fintype α] [Fintype n] [DecidableEq m]
    (E : α → Matrix n n ℂ) : ∑ a, (E a ⊗ₖ (1 : Matrix m m ℂ)) = (∑ a, E a) ⊗ₖ (1 : Matrix m m ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

lemma sum_one_kron {α n m : Type*} [Fintype α] [Fintype n] [DecidableEq m]
    (F : α → Matrix n n ℂ) : ∑ a, ((1 : Matrix m m ℂ) ⊗ₖ F a) = (1 : Matrix m m ℂ) ⊗ₖ (∑ a, F a) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma sum_submatrix {α m n : Type*} [Fintype α] (e : m → n) (M : α → Matrix n n ℂ) :
    ∑ a, (M a).submatrix e e = (∑ a, M a).submatrix e e := by
  ext i j
  simp [Matrix.sum_apply]

end T7

open T7 in
/-- **Theorem 7** (arXiv:2610.06767v1, p. 12). For all finite sets of settings `X, Y` and outcomes
`A, B`, the complex tensor-product and commuting-operator behaviours over all finite dimensions
coincide: `C^fin_tensor = C^fin_commuting` (Eq. (48)). -/
theorem solution (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorC X Y A B = CCommC X Y A B := by
  ext p
  constructor
  · rintro ⟨dA, dB, ρ, E, F, hρ, hE, hF, hp⟩
    let e : Fin dA × Fin dB ≃ Fin (dA * dB) := finProdFinEquiv
    refine ⟨dA * dB, ρ.submatrix e.symm e.symm,
      fun x a => (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)).submatrix e.symm e.symm,
      fun y b => ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b).submatrix e.symm e.symm,
      ⟨hρ.1.submatrix _, by rw [trace_reindex]; exact hρ.2⟩, fun x => ⟨fun a => ?_, ?_⟩,
      fun y => ⟨fun b => ?_, ?_⟩, fun x y a b => ?_, fun x y a b => ?_⟩
    · exact ((hE x).1 a).kronecker Matrix.PosSemidef.one |>.submatrix _
    · rw [sum_submatrix, sum_kron_one, (hE x).2, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    · exact (Matrix.PosSemidef.one.kronecker ((hF y).1 b)).submatrix _
    · rw [sum_submatrix, sum_one_kron, (hF y).2, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    · show _ * _ = _ * _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [hp, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, trace_reindex]
  · rintro ⟨d, ρ, E, F, hρ, hE, hF, hcomm, hp⟩
    let S : Set (Matrix (Fin d) (Fin d) ℂ) := Set.range (fun q : Y × B => F q.1 q.2)
    have hS : ∀ G ∈ S, Gᴴ = G := by
      rintro G ⟨q, rfl⟩
      exact ((hF q.1).1 q.2).1.eq
    obtain ⟨σ, hσ, hσX⟩ := extend_state S ρ hρ hS
    have hEA : ∀ x a, E x a ∈ Aal S := by
      intro x a
      rw [Aal, Subalgebra.mem_centralizer_iff]
      rintro G ⟨q, rfl⟩
      exact ((hcomm x q.1 a q.2).eq).symm
    have hFB : ∀ y b, F y b ∈ Bal S := by
      intro y b
      rw [Bal, Subalgebra.mem_centralizer_iff]
      intro A' hA'
      have hA'' : A' ∈ Subalgebra.centralizer ℂ S := hA'
      exact ((Subalgebra.mem_centralizer_iff ℂ).mp hA'' (F y b) ⟨(y, b), rfl⟩).symm
    refine ⟨d, d, σ, E, F, hσ, hE, hF, fun x y a b => ?_⟩
    have hmem : E x a ⊗ₖ F y b ∈ Bsp S :=
      Submodule.subset_span ⟨E x a, hEA x a, F y b, hFB y b, rfl⟩
    have hh : (E x a ⊗ₖ F y b)ᴴ = E x a ⊗ₖ F y b := by
      rw [Matrix.conjTranspose_kronecker, ((hE x).1 a).1.eq, ((hF y).1 b).1.eq]
    rw [hp, hσX _ hmem hh, mm_kron]
