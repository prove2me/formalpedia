-- Prove2me | solution 1 for QCircuitGrowth.sec2_first_proof
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:50.212192+00:00
-- url     : https://prove2.me/submissions/9967fbaa-a73c-4a0e-8f92-8d8cf3c61cf0

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Theorems.hex_53.hex_9e.Thm_QCircuitGrowth_sec2_zero_set_null
import Theorems.hex_88.hex_de.Thm_QCircuitGrowth_sec2_not_subset_closure

open MeasureTheory

open QCircuitGrowth

namespace A8QF

open Matrix
open scoped Kronecker

/-! ### Gates lie in `SU(2^n)` -/

section Embed

variable {n : ℕ}

/-- The qubits other than `i` and `j`. -/
abbrev Others (i j : Fin n) := {l : Fin n // l ≠ i ∧ l ≠ j}

/-- The first qubit of a two-qubit basis index. -/
def hiB (c : Fin 4) : Fin 2 := ⟨c.val / 2, by omega⟩

/-- The second qubit of a two-qubit basis index. -/
def loB (c : Fin 4) : Fin 2 := ⟨c.val % 2, by omega⟩

lemma hiB_enc (a b : Fin 2) : hiB (enc a b) = a := by
  apply Fin.ext
  simp only [hiB, enc]
  omega

lemma loB_enc (a b : Fin 2) : loB (enc a b) = b := by
  apply Fin.ext
  simp only [loB, enc]
  omega

lemma enc_hiB_loB (c : Fin 4) : enc (hiB c) (loB c) = c := by
  apply Fin.ext
  simp only [hiB, loB, enc]
  omega

/-- Splitting the computational basis of `n` qubits into the qubits `(i, j)` and the rest. -/
def splitEquiv (i j : Fin n) (hij : i ≠ j) : Qubits n ≃ Fin 4 × (Others i j → Fin 2) where
  toFun x := (enc (x i) (x j), fun l => x l.1)
  invFun p := fun l =>
    if h1 : l = i then hiB p.1 else if h2 : l = j then loB p.1 else p.2 ⟨l, h1, h2⟩
  left_inv x := by
    funext l
    by_cases h1 : l = i
    · subst h1
      simp [hiB_enc]
    · by_cases h2 : l = j
      · subst h2
        simp [h1, loB_enc]
      · simp [h1, h2]
  right_inv p := by
    obtain ⟨c, r⟩ := p
    have hji : j ≠ i := Ne.symm hij
    simp only [Prod.mk.injEq]
    constructor
    · simp only [dif_pos rfl, dif_neg hji]
      exact enc_hiB_loB c
    · funext l
      simp only [dif_neg l.2.1, dif_neg l.2.2]

lemma embed_eq (i j : Fin n) (hij : i ≠ j) (u : Matrix (Fin 4) (Fin 4) ℂ) :
    embed i j u = (u ⊗ₖ (1 : Matrix (Others i j → Fin 2) (Others i j → Fin 2) ℂ)).submatrix
      (splitEquiv i j hij) (splitEquiv i j hij) := by
  ext x y
  simp only [embed, Matrix.of_apply, submatrix_apply, kroneckerMap_apply, splitEquiv,
    Equiv.coe_fn_mk, one_apply]
  by_cases h : ∀ l, l ≠ i → l ≠ j → x l = y l
  · have h' : (fun l : Others i j => x l.1) = (fun l => y l.1) := by
      funext l
      exact h l.1 l.2.1 l.2.2
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬ (fun l : Others i j => x l.1) = (fun l => y l.1) := by
      intro hc
      apply h
      intro l hl1 hl2
      exact congrFun hc ⟨l, hl1, hl2⟩
    rw [if_neg h, if_neg h', mul_zero]

lemma submatrix_mem_unitary {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (e : p ≃ m) (A : Matrix m m ℂ) (hA : A ∈ unitaryGroup m ℂ) :
    A.submatrix e e ∈ unitaryGroup p ℂ := by
  rw [mem_unitaryGroup_iff] at hA ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, hA, submatrix_one_equiv]

lemma embed_mem (i j : Fin n) (hij : i ≠ j) (u : SU4) :
    embed i j (u : Matrix (Fin 4) (Fin 4) ℂ) ∈ specialUnitaryGroup (Qubits n) ℂ := by
  rw [embed_eq i j hij]
  have hu := u.2
  rw [mem_specialUnitaryGroup_iff] at hu ⊢
  constructor
  · apply submatrix_mem_unitary
    exact kronecker_mem_unitary hu.1 (one_mem _)
  · rw [det_submatrix_equiv_self, det_kronecker, hu.2, det_one, one_pow, one_pow, one_mul]

lemma blockMat_mem (B : Architecture n) (u : Fin B.size → SU4) :
    blockMat B (fun t => (u t : Matrix (Fin 4) (Fin 4) ℂ)) ∈ specialUnitaryGroup (Qubits n) ℂ := by
  unfold blockMat
  apply list_prod_mem
  intro g hg
  rw [List.mem_ofFn] at hg
  obtain ⟨t, rfl⟩ := hg
  exact embed_mem _ _ (B.distinct _ (List.get_mem _ _)) (u t)

lemma F_mem (B : Architecture n) (k : ℕ) (x : Config (k * B.size)) : F B k x ∈ SUset n := by
  unfold F constructMat SUset
  apply list_prod_mem
  intro g hg
  rw [List.mem_ofFn] at hg
  obtain ⟨t, rfl⟩ := hg
  exact blockMat_mem B (fun s => x (finProdFinEquiv (t, s)))

end Embed

/-! ### The construction map is polynomial in the real coordinates -/

section Poly

variable {m n : ℕ}

/-- `f` is a polynomial map: every real coordinate of `f x` is a real polynomial in the real
coordinates of `x ∈ SU(4)^m`. -/
def IsPolyMat (f : Config m → MatN n) : Prop :=
  ∃ P : Qubits n × Qubits n × Bool → MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ,
    ∀ x c, MvPolynomial.eval (configCoord x) (P c) = realCoord (f x) c

lemma isPolyMat_one : IsPolyMat (m := m) (n := n) (fun _ => 1) :=
  ⟨fun c => MvPolynomial.C (realCoord (1 : MatN n) c), fun x c => by simp⟩

lemma isPolyMat_mul {f g : Config m → MatN n} (hf : IsPolyMat f) (hg : IsPolyMat g) :
    IsPolyMat (fun x => f x * g x) := by
  obtain ⟨Pf, hPf⟩ := hf
  obtain ⟨Pg, hPg⟩ := hg
  refine ⟨fun c => if c.2.2 then
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, true) + Pf (c.1, k, true) * Pg (k, c.2.1, false))
    else
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, false) - Pf (c.1, k, true) * Pg (k, c.2.1, true)),
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  cases s
  · simp only [Bool.false_eq_true, if_false, map_sum, map_sub, map_mul, hPf, hPg, realCoord,
      if_true, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  · simp only [if_true, map_sum, map_add, map_mul, hPf, hPg, realCoord, Bool.false_eq_true,
      if_false, Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

lemma isPolyMat_embed (i j : Fin n) (t : Fin m) :
    IsPolyMat (fun x : Config m => embed i j (x t : Matrix (Fin 4) (Fin 4) ℂ)) := by
  refine ⟨fun c => if ∀ l, l ≠ i → l ≠ j → c.1 l = c.2.1 l then
      MvPolynomial.X (t, enc (c.1 i) (c.1 j), enc (c.2.1 i) (c.2.1 j), c.2.2) else 0,
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  simp only [realCoord, embed, Matrix.of_apply]
  split_ifs <;> simp_all [configCoord]

lemma isPolyMat_prod {L : ℕ} (f : Fin L → Config m → MatN n) (hf : ∀ l, IsPolyMat (f l)) :
    IsPolyMat (fun x => (List.ofFn fun l => f l x).prod) := by
  induction L with
  | zero => simpa using isPolyMat_one
  | succ L ih =>
    have h := isPolyMat_mul (hf 0) (ih (fun l => f l.succ) (fun l => hf l.succ))
    simpa [List.ofFn_succ, List.prod_cons] using h

lemma isPolyMat_F (B : Architecture n) (k : ℕ) : IsPolyMat (F B k) := by
  unfold F constructMat blockMat
  apply isPolyMat_prod
  intro j
  apply isPolyMat_prod
  intro t
  exact isPolyMat_embed _ _ _

lemma eval_bind₁' {σ τ : Type} (g : τ → ℝ) (h : σ → MvPolynomial τ ℝ) (φ : MvPolynomial σ ℝ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

end Poly

lemma mem_vanishing {n : ℕ} (A : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    p ∈ vanishing A ↔ ∀ a ∈ A, MvPolynomial.eval (realCoord a) p = 0 := by
  unfold vanishing
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

end A8QF

open A8QF in
/-- Section II, first proof (arXiv:2205.05668v1, p. 1). Let `K` be the least `k` such that the
Zariski closure of `U^B(k)` is all of `SU(2^n)`. For every `k < K`, almost every
`x ∈ SU(4)^{(k+1)|B|}` (Haar measure) has `F_{k+1}(x) ∉ U^B(k)`: almost all gates generated with
`k + 1` blocks cannot be generated with `k` blocks. -/
theorem solution {n : ℕ} (B : Architecture n) (K : ℕ)
    (hK : IsLeast {k | zariskiClosure (UB B k) = SUset n} K) (k : ℕ) (hk : k < K) :
    haarProd ((k + 1) * B.size) {x | F B (k + 1) x ∈ UB B k} = 0 := by
  have h2 := sec2_not_subset_closure B K hK k hk
  obtain ⟨g, hg, hgcl⟩ := Set.not_subset.mp h2
  obtain ⟨x₀, rfl⟩ := hg
  -- a polynomial vanishing on `U^B(k)` but not at `F_{k+1}(x₀)`
  have hSU : F B (k + 1) x₀ ∈ SUset n := F_mem B (k + 1) x₀
  obtain ⟨p, hp, hpne⟩ : ∃ p ∈ vanishing (UB B k),
      MvPolynomial.eval (realCoord (F B (k + 1) x₀)) p ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hgcl ⟨hSU, hc⟩
  obtain ⟨P, hP⟩ := isPolyMat_F B (k + 1)
  have key : ∀ x, MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ P p) =
      MvPolynomial.eval (realCoord (F B (k + 1) x)) p := by
    intro x
    rw [eval_bind₁', show (fun c => MvPolynomial.eval (configCoord x) (P c)) =
      realCoord (F B (k + 1) x) from funext (hP x)]
  have hnull := sec2_zero_set_null ((k + 1) * B.size) (MvPolynomial.bind₁ P p)
    ⟨x₀, by rw [key]; exact hpne⟩
  apply measure_mono_null _ hnull
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [key]
  exact (mem_vanishing _ p).mp hp _ hx
