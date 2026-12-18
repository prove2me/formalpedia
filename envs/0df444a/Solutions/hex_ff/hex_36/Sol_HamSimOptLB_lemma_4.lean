-- Prove2me | solution 1 for HamSimOptLB.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:30:54.656821+00:00
-- url     : https://prove2.me/submissions/b9824ef0-b470-4dc6-8bef-bef32b4d2584

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances

open HamSimOptLB
open SparseHamSim
open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L4

section Eig

theorem sum_eig_of_eq {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℂ) (M' : Matrix m m ℂ) (hM : M.IsHermitian) (hM' : M'.IsHermitian) (e : n ≃ m)
    (h : M' = Matrix.reindex e e M) (f : ℝ → ℝ) :
    ∑ i, f (hM'.eigenvalues i) = ∑ i, f (hM.eigenvalues i) := by
  have h1 := hM'.roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues
  have hc : M'.charpoly = M.charpoly := by rw [h, Matrix.charpoly_reindex]
  rw [hc, h2] at h1
  have h4 : Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map hM'.eigenvalues Finset.univ.val := by
    have h3 := congrArg (Multiset.map (RCLike.re : ℂ → ℝ)) h1
    simpa [Multiset.map_map, Function.comp_def] using h3
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 : Multiset.map (fun i => f (hM'.eigenvalues i)) Finset.univ.val =
      Multiset.map f (Multiset.map hM'.eigenvalues Finset.univ.val) := by rw [Multiset.map_map]; rfl
  have h6 : Multiset.map (fun i => f (hM.eigenvalues i)) Finset.univ.val =
      Multiset.map f (Multiset.map hM.eigenvalues Finset.univ.val) := by rw [Multiset.map_map]; rfl
  rw [h5, h6, h4]

theorem traceNorm_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A : Matrix n n ℂ) : traceNorm (Matrix.reindex e e A) = traceNorm A := by
  unfold traceNorm
  have hEq : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
  exact sum_eig_of_eq _ _ _ _ e hEq (fun x => Real.sqrt x)

theorem traceDist_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A B : Matrix n n ℂ) :
    traceDist (Matrix.reindex e e A) (Matrix.reindex e e B) = traceDist A B := by
  unfold traceDist
  have : Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := by ext i j; rfl
  rw [this, traceNorm_reindex]

theorem trace_reindex' {n m : Type} [Fintype n] [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)

end Eig

section Relab
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- The basis relabelling `x ↦ x ∘ σ`. -/
def bE (σ : X' ≃ X) : (X → Fin 2) ≃ (X' → Fin 2) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))

theorem bE_apply (σ : X' ≃ X) (x : X → Fin 2) (q : X') : bE σ x q = x (σ q) := rfl

theorem bE_symm_apply (σ : X' ≃ X) (x : X' → Fin 2) (q : X) : (bE σ).symm x q = x (σ.symm q) := rfl

/-- Relabel an operator along `σ : X' ≃ X`. -/
def relab (σ : X' ≃ X) (M : Op X) : Op X' := Matrix.reindex (bE σ) (bE σ) M

theorem relab_apply (σ : X' ≃ X) (M : Op X) (x y : X' → Fin 2) :
    relab σ M x y = M ((bE σ).symm x) ((bE σ).symm y) := rfl

theorem relab_mul (σ : X' ≃ X) (A B : Op X) : relab σ (A * B) = relab σ A * relab σ B := by
  unfold relab
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem relab_one (σ : X' ≃ X) : relab σ (1 : Op X) = 1 := by
  unfold relab; simp

theorem relab_conjTranspose (σ : X' ≃ X) (A : Op X) : relab σ Aᴴ = (relab σ A)ᴴ := by
  unfold relab; rw [Matrix.conjTranspose_reindex]

theorem relab_add (σ : X' ≃ X) (A B : Op X) : relab σ (A + B) = relab σ A + relab σ B := by
  ext i j; rfl

theorem relab_sub (σ : X' ≃ X) (A B : Op X) : relab σ (A - B) = relab σ A - relab σ B := by
  ext i j; rfl

theorem relab_smul (σ : X' ≃ X) (c : ℂ) (A : Op X) : relab σ (c • A) = c • relab σ A := by
  ext i j; rfl

theorem relab_sum {ι : Type} (s : Finset ι) (σ : X' ≃ X) (A : ι → Op X) :
    relab σ (∑ i ∈ s, A i) = ∑ i ∈ s, relab σ (A i) := by
  ext i j; simp only [relab_apply, Matrix.sum_apply]

theorem relab_symm_relab (σ : X' ≃ X) (A : Op X) : relab σ.symm (relab σ A) = A := by
  ext x y
  simp only [relab_apply]
  congr 1 <;> funext q <;> simp [bE_symm_apply]

theorem relab_relab_symm (σ : X' ≃ X) (A : Op X') : relab σ (relab σ.symm A) = A := by
  ext x y
  simp only [relab_apply]
  congr 1 <;> funext q <;> simp [bE_symm_apply]

theorem relab_conjBy (σ : X' ≃ X) (U ρ : Op X) : relab σ (conjBy U ρ) = conjBy (relab σ U) (relab σ ρ) := by
  unfold conjBy; rw [relab_mul, relab_mul, relab_conjTranspose]

theorem traceDist_relab (σ : X' ≃ X) (A B : Op X) : traceDist (relab σ A) (relab σ B) = traceDist A B :=
  traceDist_reindex _ A B

theorem isDensity_relab (σ : X' ≃ X) (ρ : Op X) (h : IsDensity ρ) : IsDensity (relab σ ρ) := by
  refine ⟨?_, ?_⟩
  · unfold relab
    rw [Matrix.reindex_apply]
    exact h.1.submatrix _
  · unfold relab; rw [trace_reindex']; exact h.2

theorem relab_diagonal (σ : X' ≃ X) (d : (X → Fin 2) → ℂ) :
    relab σ (Matrix.diagonal d) = Matrix.diagonal (fun x => d ((bE σ).symm x)) := by
  unfold relab
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

end Relab

end L4

namespace L4

section Diag
variable {X : Type} [Fintype X] [DecidableEq X]

theorem smul_diag (c : ℂ) (d : (X → Fin 2) → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun x => c * d x) := by
  rw [← Matrix.diagonal_smul]; rfl

theorem sum_diag {ι : Type} (s : Finset ι) (d : ι → (X → Fin 2) → ℂ) :
    ∑ i ∈ s, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i ∈ s, d i x) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem evolve_diag (τ : ℝ) (d : (X → Fin 2) → ℂ) :
    evolve τ (Matrix.diagonal d) = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * τ) * d x)) := by
  unfold evolve
  rw [smul_diag, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem list_prod_diag (l : List ((X → Fin 2) → ℂ)) :
    (l.map Matrix.diagonal).prod = Matrix.diagonal (fun x => (l.map (fun d => d x)).prod) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    simp

theorem ofFn_reverse_prod_diag {t : ℕ} (d : Fin t → (X → Fin 2) → ℂ) :
    (List.ofFn fun b => Matrix.diagonal (d b)).reverse.prod = Matrix.diagonal (fun x => ∏ b, d b x) := by
  have h : (List.ofFn fun b => Matrix.diagonal (d b)).reverse = ((List.ofFn d).reverse.map Matrix.diagonal) := by
    rw [List.map_reverse, List.map_ofFn]; rfl
  rw [h, list_prod_diag]
  congr 1; funext x
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
  rfl

end Diag

/-- The relabelling `k ↦ (k % t, k / t)` of the `L t` terms as `t` blocks of `L` terms. -/
def eqv (t L : ℕ) : Fin (L * t) ≃ Fin t × Fin L :=
  finProdFinEquiv.symm.trans (Equiv.prodComm (Fin L) (Fin t))

theorem eqv_fst (t L : ℕ) (k : Fin (L * t)) : ((eqv t L k).1 : ℕ) = k % t := by
  simp [eqv, Fin.coe_modNat]

theorem eqv_snd (t L : ℕ) (k : Fin (L * t)) : ((eqv t L k).2 : ℕ) = k / t := by
  simp [eqv, Fin.coe_divNat]

/-- The repeated coefficient vector `(a_1, …, a_1, a_2, …, a_L)` (each `t` times). -/
def rep (t : ℕ) {L : ℕ} (a : Fin L → ℝ) : Fin (L * t) → ℝ := fun k => a (eqv t L k).2

/-- Qubit relabelling for the gate instance. -/
def σ2 (t L : ℕ) : Fin (L * t) × Fin 2 ≃ (Fin t × Fin L) × Fin 2 := (eqv t L).prodCongr (Equiv.refl _)

section GateDiag
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def ind11 (j : J) (x : J × Fin 2 → Fin 2) : ℂ := if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0

theorem proj11_eq (j : J) : proj11 j = Matrix.diagonal (ind11 j) := rfl

theorem H2q_diag (a : J → ℝ) : H2q a = Matrix.diagonal (fun x => ∑ j, (a j : ℂ) * ind11 j x) := by
  unfold H2q
  simp_rw [proj11_eq, smul_diag]
  rw [sum_diag]

end GateDiag

theorem U2q_diag {L : ℕ} (a : Fin L → ℝ) :
    U2q a = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) * ∑ j, (a j : ℂ) * ind11 j x)) := by
  unfold U2q; rw [H2q_diag, evolve_diag]

theorem U2qTD_diag (t : ℕ) {L : ℕ} (a : Fin L → ℝ) :
    U2qTD t a = Matrix.diagonal (fun x => ∏ b : Fin t,
      Complex.exp (-(Complex.I * (1 : ℝ)) * ∑ j, (a j : ℂ) * ind11 (b, j) x)) := by
  unfold U2qTD
  have h : ∀ b : Fin t, evolve 1 (H2qBlock a b) =
      Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) * ∑ j, (a j : ℂ) * ind11 (b, j) x)) := by
    intro b
    unfold H2qBlock
    simp_rw [proj11_eq, smul_diag]
    rw [sum_diag, evolve_diag]
  simp_rw [h]
  rw [ofFn_reverse_prod_diag]

theorem relab_U2qTD (t L : ℕ) (a : Fin L → ℝ) : relab (σ2 t L) (U2qTD t a) = U2q (rep t a) := by
  rw [U2qTD_diag, U2q_diag, relab_diagonal]
  congr 1; funext x'
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  congr 2
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (eqv t L).symm _ _ (fun bj => ?_)
  simp [ind11, bE_symm_apply, σ2, rep, Equiv.prodCongr_symm]

section QueryDiag
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def ind1 (j : J) (x : J → Fin 2) : ℂ := if x j = 1 then 1 else 0

theorem proj1_eq (j : J) : proj1 j = Matrix.diagonal (ind1 j) := rfl

end QueryDiag

/-- The block signs read as one sign vector of length `L t`. -/
def repS {t L : ℕ} (s : Fin t → Fin L → ℤˣ) : Fin (L * t) → ℤˣ := fun k => s (eqv t L k).1 (eqv t L k).2

theorem U1q_diag {L : ℕ} (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    U1q a s = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) *
      ∑ j, ((((s j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 j x)) := by
  unfold U1q H1q
  simp_rw [proj1_eq, smul_diag]
  rw [sum_diag, evolve_diag]

theorem U1qTD_diag (t : ℕ) {L : ℕ} (a : Fin L → ℝ) (s : Fin t → Fin L → ℤˣ) :
    U1qTD t a s = Matrix.diagonal (fun x => ∏ b : Fin t, Complex.exp (-(Complex.I * (1 : ℝ)) *
      ∑ j, ((((s b j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 (b, j) x)) := by
  unfold U1qTD
  have h : ∀ b : Fin t, evolve 1 (H1qBlock a s b) = Matrix.diagonal (fun x => Complex.exp
      (-(Complex.I * (1 : ℝ)) * ∑ j, ((((s b j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 (b, j) x)) := by
    intro b
    unfold H1qBlock
    simp_rw [proj1_eq, smul_diag]
    rw [sum_diag, evolve_diag]
  simp_rw [h]
  rw [ofFn_reverse_prod_diag]

theorem relab_U1qTD (t L : ℕ) (a : Fin L → ℝ) (s : Fin t → Fin L → ℤˣ) :
    relab (eqv t L) (U1qTD t a s) = U1q (rep t a) (repS s) := by
  rw [U1qTD_diag, U1q_diag, relab_diagonal]
  congr 1; funext x'
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  congr 2
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (eqv t L).symm _ _ (fun bj => ?_)
  simp [ind1, bE_symm_apply, rep, repS]

end L4

namespace L4

section GateMap
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem mem_map_symm (τ : Y ≃ X) (s : Finset X) (y : Y) :
    y ∈ s.map τ.symm.toEmbedding ↔ τ y ∈ s := by
  rw [Finset.mem_map_equiv]; simp

/-- The equivalence between the supports of a gate and of its relabelling. -/
def suppEquiv (τ : Y ≃ X) (s : Finset X) : {y // y ∈ s.map τ.symm.toEmbedding} ≃ {x // x ∈ s} where
  toFun y := ⟨τ y.1, (mem_map_symm τ s y.1).mp y.2⟩
  invFun x := ⟨τ.symm x.1, (mem_map_symm τ s _).mpr (by simpa using x.2)⟩
  left_inv y := by ext; simp
  right_inv x := by ext; simp

theorem reindex_unitary {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m)
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at *
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hU]
  exact Matrix.submatrix_one_equiv e.symm

/-- Relabel a gate along `τ : Y ≃ X`. -/
def gmap (τ : Y ≃ X) (g : Gate X) : Gate Y where
  support := g.support.map τ.symm.toEmbedding
  one_le_card := by rw [Finset.card_map]; exact g.one_le_card
  card_le_two := by rw [Finset.card_map]; exact g.card_le_two
  u := Matrix.reindex (Equiv.arrowCongr (suppEquiv τ g.support) (Equiv.refl (Fin 2))).symm
        (Equiv.arrowCongr (suppEquiv τ g.support) (Equiv.refl (Fin 2))).symm g.u
  unitary := reindex_unitary _ _ g.unitary

theorem gmap_card (τ : Y ≃ X) (g : Gate X) : (gmap τ g).support.card = g.support.card := by
  show (g.support.map τ.symm.toEmbedding).card = _
  rw [Finset.card_map]

theorem gmap_op (τ : Y ≃ X) (g : Gate X) : (gmap τ g).op = relab τ g.op := by
  ext y y'
  simp only [Gate.op, embedOp, relab_apply, Matrix.of_apply]
  have hc : (∀ q, q ∉ (gmap τ g).support → y q = y' q) ↔
      (∀ q, q ∉ g.support → (bE τ).symm y q = (bE τ).symm y' q) := by
    constructor
    · intro h q hq
      simp only [bE_symm_apply]
      apply h
      show τ.symm q ∉ g.support.map τ.symm.toEmbedding
      rw [mem_map_symm]; simpa using hq
    · intro h q hq
      have hq' : τ q ∉ g.support := by
        intro hm; apply hq
        show q ∈ g.support.map τ.symm.toEmbedding
        rw [mem_map_symm]; exact hm
      have := h (τ q) hq'
      simpa [bE_symm_apply] using this
  by_cases h : ∀ q, q ∉ (gmap τ g).support → y q = y' q
  · rw [if_pos h, if_pos (hc.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem relab_list_prod (τ : Y ≃ X) (l : List (Op X)) : relab τ l.prod = (l.map (relab τ)).prod := by
  induction l with
  | nil => simp [relab_one]
  | cons A l ih => rw [List.prod_cons, relab_mul, ih, List.map_cons, List.prod_cons]

/-- Relabel a circuit. -/
def cmap (τ : Y ≃ X) (c : Circuit X) : Circuit Y := c.map (gmap τ)

theorem cmap_unitary (τ : Y ≃ X) (c : Circuit X) : (cmap τ c).unitary = relab τ c.unitary := by
  unfold Circuit.unitary cmap
  rw [relab_list_prod, List.map_map, List.map_reverse, List.map_map]
  have h : (Gate.op ∘ gmap τ) = (relab τ ∘ Gate.op) := funext (fun g => gmap_op τ g)
  rw [h]

theorem cmap_count (τ : Y ≃ X) (c : Circuit X) : (cmap τ c).twoQubitCount = c.twoQubitCount := by
  unfold Circuit.twoQubitCount cmap
  rw [List.countP_map]
  congr 1
  funext g
  simp [gmap_card]

end GateMap

section Ancilla
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

theorem relab_withZeroAncilla (σ : X' ≃ X) (m : ℕ) (ρ : Op X) :
    relab (σ.sumCongr (Equiv.refl (Fin m))) (withZeroAncilla m ρ) = withZeroAncilla m (relab σ ρ) := by
  ext y y'
  simp only [relab_apply, withZeroAncilla, Matrix.of_apply, bE_symm_apply]
  simp [Equiv.sumCongr_symm, bE_symm_apply]
  rfl

theorem traceAncilla_relab (σ : X' ≃ X) (m : ℕ) (M : Op (X ⊕ Fin m)) :
    traceAncilla m (relab (σ.sumCongr (Equiv.refl (Fin m))) M) = relab σ (traceAncilla m M) := by
  ext x y
  simp only [traceAncilla, relab_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1 <;> funext q <;> rcases q with q | q <;> simp [bE_symm_apply, Equiv.sumCongr_symm]

theorem dilation_relab (σ : X' ≃ X) {m : ℕ} (W : Circuit (X ⊕ Fin m)) (ρ : Op X) :
    dilationChannel (cmap (σ.sumCongr (Equiv.refl (Fin m))) W) (relab σ ρ) =
      relab σ (dilationChannel W ρ) := by
  unfold dilationChannel
  rw [cmap_unitary, ← relab_withZeroAncilla, ← relab_conjTranspose, ← relab_mul, ← relab_mul,
    traceAncilla_relab]

theorem isGateChannel_relab (σ : X' ≃ X) (G : ℕ) (E : Op X → Op X) (hE : IsGateChannel G E) :
    IsGateChannel G (fun ρ' => relab σ (E (relab σ.symm ρ'))) := by
  obtain ⟨k, p, m, W, hp0, hp1, hG, hEq⟩ := hE
  refine ⟨k, p, m, fun r => cmap (σ.sumCongr (Equiv.refl (Fin (m r)))) (W r), hp0, hp1,
    fun r => by rw [cmap_count]; exact hG r, fun ρ' => ?_⟩
  show relab σ (E (relab σ.symm ρ')) = _
  rw [hEq, relab_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [relab_smul, ← dilation_relab, relab_relab_symm]

end Ancilla

end L4

namespace L4

section QueryMap
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- Relabel a Kraus channel. -/
def kmap (σ : X' ≃ X) (Φ : KrausChannel X) : KrausChannel X' where
  n := Φ.n
  K := fun i => relab σ (Φ.K i)
  trace_preserving := by
    have h : ∀ i, (relab σ (Φ.K i))ᴴ * relab σ (Φ.K i) = relab σ ((Φ.K i)ᴴ * Φ.K i) := by
      intro i; rw [relab_mul, relab_conjTranspose]
    simp_rw [h]
    rw [← relab_sum, Φ.trace_preserving, relab_one]

theorem kmap_apply (σ : X' ≃ X) (Φ : KrausChannel X) (ρ' : Op X') :
    (kmap σ Φ).apply ρ' = relab σ (Φ.apply (relab σ.symm ρ')) := by
  unfold KrausChannel.apply
  rw [relab_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show relab σ (Φ.K i) * ρ' * (relab σ (Φ.K i))ᴴ = _
  conv_lhs => rw [← relab_relab_symm σ ρ']
  rw [← relab_conjTranspose, ← relab_mul, ← relab_mul]

/-- Relabel the queries (and map the outputs) of a decision tree. -/
def tmap {I I' A C C' : Type} (e : I' ≃ I) (f : C → C') : QTree I A C → QTree I' A C'
  | .leaf c => .leaf (f c)
  | .query i next => .query (e.symm i) (fun x => tmap e f (next x))

theorem run_tmap {I I' A C C' : Type} (e : I' ≃ I) (f : C → C') (O : I → A) (T : QTree I A C) :
    (tmap e f T).run (O ∘ e) = f (T.run O) := by
  induction T with
  | leaf c => rfl
  | query i next ih =>
    show (tmap e f (next ((O ∘ e) (e.symm i)))).run (O ∘ e) = f ((next (O i)).run O)
    rw [ih]
    simp

theorem depth_tmap {I I' A C C' : Type} (e : I' ≃ I) (f : C → C') (T : QTree I A C) (Q : ℕ)
    (h : T.DepthLE Q) : (tmap e f T).DepthLE Q := by
  induction T generalizing Q with
  | leaf c => trivial
  | query i next ih =>
    cases Q with
    | zero => exact h.elim
    | succ Q => exact fun x => ih x Q (h x)

/-- Relabel a query algorithm. -/
def amap {I I' A : Type} (σ : X' ≃ X) (e : I' ≃ I) (alg : QueryAlgorithm I A X) : QueryAlgorithm I' A X' where
  k := alg.k
  p := alg.p
  tree := fun r => tmap e (kmap σ) (alg.tree r)
  nonneg := alg.nonneg
  sum_eq_one := alg.sum_eq_one

theorem amap_makes {I I' A : Type} (σ : X' ≃ X) (e : I' ≃ I) (alg : QueryAlgorithm I A X) (Q : ℕ)
    (h : alg.MakesAtMost Q) : (amap σ e alg).MakesAtMost Q :=
  fun r => depth_tmap e (kmap σ) (alg.tree r) Q (h r)

theorem amap_output {I I' A : Type} (σ : X' ≃ X) (e : I' ≃ I) (alg : QueryAlgorithm I A X) (O : I → A)
    (ρ' : Op X') : (amap σ e alg).output (O ∘ e) ρ' = relab σ (alg.output O (relab σ.symm ρ')) := by
  unfold QueryAlgorithm.output
  rw [relab_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  show ((alg.p r : ℝ) : ℂ) • ((tmap e (kmap σ) (alg.tree r)).run (O ∘ e)).apply ρ' = _
  rw [run_tmap, kmap_apply, relab_smul]

end QueryMap

end L4

namespace L4

section Cost

theorem eqv_symm_val (t L : ℕ) (p : Fin t × Fin L) : ((eqv t L).symm p : ℕ) = p.1 + t * p.2 := by
  simp [eqv, finProdFinEquiv_apply_val]

theorem tail_rep (t L : ℕ) (a : Fin L → ℝ) (N : ℕ) :
    tailMass (rep t a) N = ∑ p : Fin t × Fin L, (if N ≤ (p.1 : ℕ) + t * p.2 then a p.2 else 0) := by
  unfold tailMass rep
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (eqv t L) _ _ (fun k => ?_)
  have h := eqv_symm_val t L (eqv t L k)
  rw [Equiv.symm_apply_apply] at h
  simp only [← h]

theorem count_ge (t r : ℕ) (hr : r ≤ t) :
    ∑ b : Fin t, (if r ≤ (b : ℕ) then (1 : ℝ) else 0) = (t : ℝ) - r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if r ≤ i then (1 : ℝ) else 0) t, Finset.sum_boole]
  have h : (Finset.range t).filter (fun i => r ≤ i) = Finset.Ico r t := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h, Nat.card_Ico, Nat.cast_sub hr]

theorem tail_rep_ge1 (t L : ℕ) (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (N K r : ℕ) (hN : N ≤ K * t + r)
    (hr : r ≤ t) : ((t : ℝ) - r) * tailMass a K ≤ tailMass (rep t a) N := by
  rw [tail_rep]
  have h1 : ∑ p : Fin t × Fin L, (if r ≤ (p.1 : ℕ) ∧ K ≤ (p.2 : ℕ) then a p.2 else 0) ≤
      ∑ p : Fin t × Fin L, (if N ≤ (p.1 : ℕ) + t * p.2 then a p.2 else 0) := by
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : r ≤ (p.1 : ℕ) ∧ K ≤ (p.2 : ℕ)
    · have : N ≤ (p.1 : ℕ) + t * p.2 := by
        have := Nat.mul_le_mul_right t hp.2
        nlinarith [hp.1]
      rw [if_pos hp, if_pos this]
    · rw [if_neg hp]; split_ifs <;> simp [ha]
  refine le_trans (le_of_eq ?_) h1
  rw [Fintype.sum_prod_type]
  simp_rw [ite_and]
  have : ∀ b : Fin t, (∑ j : Fin L, (if r ≤ (b : ℕ) then (if K ≤ (j : ℕ) then a j else 0) else 0)) =
      (if r ≤ (b : ℕ) then (1 : ℝ) else 0) * tailMass a K := by
    intro b
    unfold tailMass
    rw [Finset.sum_filter]
    split_ifs <;> simp
  simp_rw [this]
  rw [← Finset.sum_mul, count_ge t r hr]

theorem tail_rep_ge2 (t L : ℕ) (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (N K : ℕ) (hN : N ≤ (K + 1) * t) :
    (t : ℝ) * tailMass a (K + 1) ≤ tailMass (rep t a) N := by
  have h := tail_rep_ge1 t L a ha N (K + 1) 0 (by simpa using hN) (Nat.zero_le t)
  simpa using h

theorem tailMass_nonneg {L : ℕ} (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (K : ℕ) : 0 ≤ tailMass a K :=
  Finset.sum_nonneg (fun i _ => ha i)

theorem tailMass_top {L : ℕ} (a : Fin L → ℝ) : tailMass a L = 0 := by
  unfold tailMass
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact absurd i.2 (not_lt.mpr hi)

theorem splitCost_le {L : ℕ} (a : Fin L → ℝ) (t ϵ : ℝ) (K : ℕ) (hK : K ≤ L) :
    splitCost a t ϵ ≤ (K : ℝ) * t + t ^ 2 * tailMass a K ^ 2 / ϵ := by
  unfold splitCost
  exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))

theorem cost_compare (t : ℕ) (ht : 1 ≤ t) {L : ℕ} (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (ϵ : ℝ) (hϵ : 0 < ϵ) :
    (1 / 4) * splitCost a (t : ℝ) ϵ ≤ splitCost (rep t a) 1 ϵ := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  conv_rhs => unfold splitCost
  apply Finset.le_inf'
  intro N hN
  rw [Finset.mem_range] at hN
  have hl0 : 0 ≤ tailMass (rep t a) N := tailMass_nonneg _ (fun k => ha _) N
  by_cases hNL : N = L * t
  · -- the full deterministic part
    have h1 := splitCost_le a t ϵ L le_rfl
    rw [tailMass_top] at h1
    have h2 : (0 : ℝ) ≤ 1 ^ 2 * tailMass (rep t a) N ^ 2 / ϵ := by positivity
    have h3 : (N : ℝ) = L * t := by exact_mod_cast hNL
    have hLt : (0 : ℝ) ≤ L * t := by positivity
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_div, add_zero] at h1
    nlinarith
  · have hlt : N < L * t := by omega
    set K := N / t with hK
    set r := N % t with hr
    have hNKr : N = K * t + r := by rw [hK, hr, mul_comm]; exact (Nat.div_add_mod N t).symm
    have hrt : r < t := Nat.mod_lt N (by omega)
    have hKL : K < L := by
      rw [hK]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
    have hNr : (N : ℝ) = K * t + r := by exact_mod_cast hNKr
    by_cases h2r : t ≤ 2 * r
    · have hb := tail_rep_ge2 t L a ha N K (by rw [hNKr, add_mul, one_mul]; omega)
      have hc := splitCost_le a t ϵ (K + 1) hKL
      have hlK1 : 0 ≤ tailMass a (K + 1) := tailMass_nonneg a ha _
      have hsq : ((t : ℝ) * tailMass a (K + 1)) ^ 2 ≤ tailMass (rep t a) N ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hb 2
      have hdiv : (t : ℝ) ^ 2 * tailMass a (K + 1) ^ 2 / ϵ ≤ 1 ^ 2 * tailMass (rep t a) N ^ 2 / ϵ := by
        rw [one_pow, one_mul]
        apply div_le_div_of_nonneg_right _ hϵ.le
        rw [← mul_pow]; exact hsq
      have h2r' : (t : ℝ) ≤ 2 * r := by exact_mod_cast h2r
      have hpos : (0 : ℝ) ≤ (t : ℝ) ^ 2 * tailMass a (K + 1) ^ 2 / ϵ := by positivity
      push_cast at hc
      nlinarith
    · have hb := tail_rep_ge1 t L a ha N K r (le_of_eq hNKr) hrt.le
      have hc := splitCost_le a t ϵ K hKL.le
      have hlK : 0 ≤ tailMass a K := tailMass_nonneg a ha _
      have h2r' : 2 * (r : ℝ) < t := by exact_mod_cast (not_le.mp h2r)
      have hb2 : (t : ℝ) / 2 * tailMass a K ≤ tailMass (rep t a) N := by
        refine le_trans ?_ hb
        apply mul_le_mul_of_nonneg_right _ hlK
        linarith
      have hsq : ((t : ℝ) / 2 * tailMass a K) ^ 2 ≤ tailMass (rep t a) N ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb2 2
      have hdiv : (t : ℝ) ^ 2 * tailMass a K ^ 2 / ϵ ≤ 4 * (1 ^ 2 * tailMass (rep t a) N ^ 2 / ϵ) := by
        rw [one_pow, one_mul, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hϵ.le
        nlinarith [hsq]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith

theorem hard_rep (t : ℕ) (ht : 1 ≤ t) {L : ℕ} (a : Fin L → ℝ) (ha : IsHardCoeff a) : IsHardCoeff (rep t a) := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨?_, fun i => h2 _, fun i => h3 _⟩
  intro i j hij
  apply h1
  show (eqv t L i).2 ≤ (eqv t L j).2
  rw [Fin.le_iff_val_le_val, eqv_snd, eqv_snd]
  exact Nat.div_le_div_right hij

end Cost

end L4

open L4 in
theorem solution :
    ((∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ ϵ₀ > (0 : ℝ),
        ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
        ∀ (G : ℕ) (E : Op (Fin L × Fin 2) → Op (Fin L × Fin 2)), IsGateChannel G E →
        (∀ ρ, IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ) →
        c * splitCost a 1 ϵ ≤ (G : ℝ) + C) →
      (∃ c' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ ϵ₀' > (0 : ℝ),
        ∀ t : ℕ, 1 ≤ t → ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀' →
        ∀ (G : ℕ) (E : Op ((Fin t × Fin L) × Fin 2) → Op ((Fin t × Fin L) × Fin 2)),
        IsGateChannel G E →
        (∀ ρ, IsDensity ρ → traceDist (conjBy (U2qTD t a) ρ) (E ρ) ≤ ϵ) →
        c' * splitCost a (t : ℝ) ϵ ≤ (G : ℝ) + C')) ∧
    ((∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ ϵ₀ > (0 : ℝ),
        ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
        ∃ μ : (Fin L → ℤˣ) → ℝ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)), alg.MakesAtMost Q →
        (∀ ρ, IsDensity ρ →
          ∑ s, μ s * traceDist (conjBy (U1q a s) ρ) (alg.output (signOracle s) ρ) ≤ ϵ) →
        c * splitCost a 1 ϵ ≤ (Q : ℝ) + C) →
      (∃ c' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ ϵ₀' > (0 : ℝ),
        ∀ t : ℕ, 1 ≤ t → ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀' →
        ∃ μ : (Fin t → Fin L → ℤˣ) → ℝ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin t × Fin L) ℤˣ (Fin t × Fin L)), alg.MakesAtMost Q →
        (∀ ρ, IsDensity ρ →
          ∑ s, μ s * traceDist (conjBy (U1qTD t a s) ρ) (alg.output (blockSignOracle s) ρ) ≤ ϵ) →
        c' * splitCost a (t : ℝ) ϵ ≤ (Q : ℝ) + C')) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, C, hC, ϵ₀, hϵ₀, hyp⟩
    refine ⟨c / 4, by positivity, C, hC, ϵ₀, hϵ₀, ?_⟩
    intro t ht L a ha ϵ hϵ hϵ₀' G E hE happrox
    have hE' := isGateChannel_relab (σ2 t L) G E hE
    have h := hyp (L * t) (rep t a) (hard_rep t ht a ha) ϵ hϵ hϵ₀' G _ hE' ?_
    · have hcmp := cost_compare t ht a (fun i => (ha.2.1 i).le) ϵ hϵ
      calc c / 4 * splitCost a (t : ℝ) ϵ = c * ((1 / 4) * splitCost a (t : ℝ) ϵ) := by ring
        _ ≤ c * splitCost (rep t a) 1 ϵ := mul_le_mul_of_nonneg_left hcmp hc.le
        _ ≤ (G : ℝ) + C := h
    · intro ρ' hρ'
      have hρ : IsDensity (relab (σ2 t L).symm ρ') := isDensity_relab (σ2 t L).symm ρ' hρ'
      have hA := happrox _ hρ
      show traceDist (conjBy (U2q (rep t a)) ρ') (relab (σ2 t L) (E (relab (σ2 t L).symm ρ'))) ≤ ϵ
      have e1 : conjBy (U2q (rep t a)) ρ' =
          relab (σ2 t L) (conjBy (U2qTD t a) (relab (σ2 t L).symm ρ')) := by
        rw [relab_conjBy, relab_U2qTD, relab_relab_symm]
      rw [e1, traceDist_relab]
      exact hA
  · rintro ⟨c, hc, C, hC, ϵ₀, hϵ₀, hyp⟩
    refine ⟨c / 4, by positivity, C, hC, ϵ₀, hϵ₀, ?_⟩
    intro t ht L a ha ϵ hϵ hϵ₀'
    obtain ⟨μ', hμ0, hμ1, hμ⟩ := hyp (L * t) (rep t a) (hard_rep t ht a ha) ϵ hϵ hϵ₀'
    let φ : (Fin t → Fin L → ℤˣ) ≃ (Fin (L * t) → ℤˣ) :=
      (Equiv.curry (Fin t) (Fin L) ℤˣ).symm.trans (Equiv.arrowCongr (eqv t L).symm (Equiv.refl ℤˣ))
    have hφ : ∀ s, φ s = repS s := fun s => rfl
    refine ⟨fun s => μ' (repS s), fun s => hμ0 _, ?_, ?_⟩
    · rw [← hμ1]
      exact Fintype.sum_equiv φ _ _ (fun s => by rw [hφ])
    · intro Q alg hQ happrox
      have hQ' := amap_makes (eqv t L) (eqv t L) alg Q hQ
      have h := hμ Q (amap (eqv t L) (eqv t L) alg) hQ' ?_
      · have hcmp := cost_compare t ht a (fun i => (ha.2.1 i).le) ϵ hϵ
        calc c / 4 * splitCost a (t : ℝ) ϵ = c * ((1 / 4) * splitCost a (t : ℝ) ϵ) := by ring
          _ ≤ c * splitCost (rep t a) 1 ϵ := mul_le_mul_of_nonneg_left hcmp hc.le
          _ ≤ (Q : ℝ) + C := h
      · intro ρ' hρ'
        have hρ : IsDensity (relab (eqv t L).symm ρ') := isDensity_relab (eqv t L).symm ρ' hρ'
        have hA := happrox _ hρ
        have hsum : ∑ s', μ' s' * traceDist (conjBy (U1q (rep t a) s') ρ')
            ((amap (eqv t L) (eqv t L) alg).output (signOracle s') ρ') =
            ∑ s, μ' (repS s) * traceDist (conjBy (U1q (rep t a) (repS s)) ρ')
              ((amap (eqv t L) (eqv t L) alg).output (signOracle (repS s)) ρ') :=
          (Fintype.sum_equiv φ _ _ (fun s => by rw [hφ])).symm
        rw [hsum]
        refine le_trans (le_of_eq ?_) hA
        refine Finset.sum_congr rfl (fun s _ => ?_)
        congr 1
        have e1 : conjBy (U1q (rep t a) (repS s)) ρ' =
            relab (eqv t L) (conjBy (U1qTD t a s) (relab (eqv t L).symm ρ')) := by
          rw [relab_conjBy, relab_U1qTD, relab_relab_symm]
        have e2 : (amap (eqv t L) (eqv t L) alg).output (signOracle (repS s)) ρ' =
            relab (eqv t L) (alg.output (blockSignOracle s) (relab (eqv t L).symm ρ')) := by
          have : signOracle (repS s) = blockSignOracle s ∘ eqv t L := rfl
          rw [this, amap_output]
        rw [e1, e2, traceDist_relab]
