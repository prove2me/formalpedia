-- Prove2me | solution 1 for QACTC0.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:48:55.386658+00:00
-- url     : https://prove2.me/submissions/0a1832c7-6452-4ebc-862b-3307629f7df2

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open scoped Kronecker

namespace L22

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev U1 := Matrix.unitaryGroup Bool ℂ

/-- The empty multi-qubit layer. -/
def emptyLayer : QACLayer V := ⟨∅, by simp, by simp⟩

lemma emptyLayer_matrix : (emptyLayer : QACLayer V).matrix = 1 := by
  simp [QACLayer.matrix, emptyLayer]

/-- A circuit as a list: initial one-qubit layer and (one-qubit layer, multi layer) pairs. -/
structure LC (V : Type) [Fintype V] [DecidableEq V] where
  L0 : V → U1
  pairs : List ((V → U1) × QACLayer V)

noncomputable def pm (p : (V → U1) × QACLayer V) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorLayer p.1 * p.2.matrix

noncomputable def LC.mat (c : LC V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (c.pairs.map pm).reverse.prod * tensorLayer c.L0

noncomputable def cnt (L : V → U1) : ℕ := (Finset.univ.filter fun v => L v ≠ 1).card

noncomputable def LC.gates (c : LC V) : ℕ :=
  (c.pairs.map (fun p => p.2.supp.card + cnt p.1)).sum + cnt c.L0

def LC.toQAC (c : LC V) : QACCircuit V c.pairs.length where
  oneQ := Fin.cons c.L0 (fun j => (c.pairs.get j).1)
  multi j := (c.pairs.get j).2

lemma LC.toQAC_matrix (c : LC V) : c.toQAC.matrix = c.mat := by
  unfold QACCircuit.matrix LC.mat LC.toQAC
  simp only [Fin.cons_succ, Fin.cons_zero]
  congr 3
  conv_rhs => rw [← List.ofFn_get c.pairs]
  rw [List.map_ofFn]
  rfl

lemma card_filter_prod {n : ℕ} (f : Fin (n + 1) → V → U1) :
    (Finset.univ.filter fun jv : Fin (n + 1) × V => f jv.1 jv.2 ≠ 1).card =
      ∑ j, cnt (f j) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [cnt, Finset.card_filter]

lemma LC.toQAC_gates (c : LC V) : gateCount c.toQAC = c.gates := by
  unfold gateCount LC.gates LC.toQAC
  simp only
  rw [card_filter_prod, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hR : (c.pairs.map (fun p => p.2.supp.card + cnt p.1)).sum =
      ∑ x, ((c.pairs.get x).2.supp.card + cnt (c.pairs.get x).1) := by
    conv_lhs => rw [← List.ofFn_get c.pairs]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hR, Finset.sum_add_distrib]
  ring

/-- A `QACCircuit` as a list circuit. -/
def ofQAC {d : ℕ} (C : QACCircuit V d) : LC V :=
  ⟨C.oneQ 0, List.ofFn fun j => (C.oneQ j.succ, C.multi j)⟩

lemma ofQAC_len {d : ℕ} (C : QACCircuit V d) : (ofQAC C).pairs.length = d := by
  simp [ofQAC]

lemma ofQAC_mat {d : ℕ} (C : QACCircuit V d) : (ofQAC C).mat = C.matrix := by
  unfold LC.mat ofQAC QACCircuit.matrix
  rw [List.map_ofFn]
  rfl

lemma ofQAC_gates {d : ℕ} (C : QACCircuit V d) : (ofQAC C).gates = gateCount C := by
  unfold LC.gates ofQAC gateCount
  rw [card_filter_prod, Fin.sum_univ_succ, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Finset.sum_add_distrib]
  ring

/-- Composition `c₂ ∘ c₁` separated by an empty layer. -/
def compL (c₂ c₁ : LC V) : LC V := ⟨c₁.L0, c₁.pairs ++ (c₂.L0, emptyLayer) :: c₂.pairs⟩

lemma compL_len (c₂ c₁ : LC V) : (compL c₂ c₁).pairs.length = c₁.pairs.length + 1 + c₂.pairs.length := by
  simp [compL]; ring

lemma compL_mat (c₂ c₁ : LC V) : (compL c₂ c₁).mat = c₂.mat * c₁.mat := by
  unfold LC.mat compL
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.prod_append,
    List.prod_cons, List.prod_nil, pm, emptyLayer_matrix, Matrix.mul_one, List.append_assoc,
    List.singleton_append]
  simp only [Matrix.mul_assoc]

lemma compL_gates (c₂ c₁ : LC V) : (compL c₂ c₁).gates = c₁.gates + c₂.gates := by
  unfold LC.gates compL
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, emptyLayer]
  simp
  ring

lemma tensorLayer_star (L : V → U1) :
    tensorLayer (fun v => star (L v)) = (tensorLayer L)ᴴ := by
  ext x y
  simp only [tensorLayer, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [Unitary.coe_star, Matrix.star_apply]

lemma layer_herm (L : QACLayer V) : (L.matrix)ᴴ = L.matrix := by
  unfold QACLayer.matrix
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply, star_prod]
  apply Finset.prod_congr rfl
  intro S _
  split_ifs <;> simp

/-- The adjoint circuit. -/
def adjAux : (V → U1) → List ((V → U1) × QACLayer V) → LC V
  | L0, [] => ⟨fun v => star (L0 v), []⟩
  | L0, p :: rest => ⟨(adjAux p.1 rest).L0, (adjAux p.1 rest).pairs ++ [(fun v => star (L0 v), p.2)]⟩

lemma adjAux_mat (ps : List ((V → U1) × QACLayer V)) :
    ∀ L0 : V → U1, (adjAux L0 ps).mat = (LC.mat ⟨L0, ps⟩)ᴴ := by
  induction ps with
  | nil =>
    intro L0
    simp only [adjAux, LC.mat, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mul]
    exact tensorLayer_star L0
  | cons p rest ih =>
    intro L0
    have h := ih p.1
    simp only [adjAux, LC.mat] at h ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [Matrix.mul_assoc, h]
    simp only [pm, Matrix.conjTranspose_mul, layer_herm, tensorLayer_star]
    simp only [Matrix.mul_assoc]

lemma cnt_star (L : V → U1) : cnt (fun v => star (L v)) = cnt L := by
  unfold cnt
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro h h'; apply h; rw [h', star_one]
  · intro h h'; apply h; rw [← star_star (L v), h', star_one]

lemma adjAux_gates (ps : List ((V → U1) × QACLayer V)) :
    ∀ L0 : V → U1, (adjAux L0 ps).gates = LC.gates ⟨L0, ps⟩ := by
  induction ps with
  | nil => intro L0; simp [adjAux, LC.gates, cnt_star]
  | cons p rest ih =>
    intro L0
    have h := ih p.1
    simp only [adjAux, LC.gates] at h ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, cnt_star]
    omega

lemma adjAux_len (ps : List ((V → U1) × QACLayer V)) :
    ∀ L0 : V → U1, (adjAux L0 ps).pairs.length = ps.length := by
  induction ps with
  | nil => intro L0; simp [adjAux]
  | cons p rest ih => intro L0; simp [adjAux, ih]

lemma cnt_le (L : V → U1) : cnt L ≤ Fintype.card V := by
  unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)

lemma tensorLayer_mul (a b : V → U1) :
    tensorLayer a * tensorLayer b = tensorLayer (fun v => a v * b v) := by
  ext x y
  simp only [tensorLayer, Matrix.mul_apply, Matrix.of_apply, Submonoid.coe_mul]
  simp only [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

lemma tensorLayer_one : tensorLayer (fun _ : V => (1 : U1)) = 1 := by
  ext x y
  simp only [tensorLayer, Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma tensorLayer_unitary (L : V → U1) :
    tensorLayer L ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, ← tensorLayer_star, tensorLayer_mul]
  simp only [Unitary.star_mul_self]
  exact tensorLayer_one

lemma layer_unitary (L : QACLayer V) : L.matrix ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, layer_herm]
  unfold QACLayer.matrix
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro S _
  split_ifs <;> simp

lemma circuit_unitary {d : ℕ} (C : QACCircuit V d) :
    C.matrix ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  unfold QACCircuit.matrix
  apply Submonoid.mul_mem _ _ (tensorLayer_unitary _)
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨j, rfl⟩ := hM
  exact Submonoid.mul_mem _ (tensorLayer_unitary _) (layer_unitary _)

noncomputable def Xm : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else 1

lemma Xm_unitary : Xm ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  cases a <;> cases b <;> simp [Xm, Matrix.mul_apply, Matrix.star_apply]

noncomputable def Xu : U1 := ⟨Xm, Xm_unitary⟩


/-! ### Hadamard -/

noncomputable def hc : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma hc_sq : hc * hc = 1 / 2 := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  unfold hc
  rw [← Complex.ofReal_mul, h]; push_cast; ring

noncomputable def Hm : Matrix Bool Bool ℂ := Matrix.of fun a b => hc * (if a && b then -1 else 1)

lemma hc_star : star hc = hc := by
  unfold hc; rw [Complex.star_def, Complex.conj_ofReal]

lemma hc_conj : (starRingEnd ℂ) hc = hc := hc_star

lemma Hm_unitary : Hm ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  cases a <;> cases b <;>
    simp [Hm, Matrix.mul_apply, Matrix.star_apply, hc_star, hc_conj] <;>
    linear_combination (2 : ℂ) * hc_sq

noncomputable def Hu : U1 := ⟨Hm, Hm_unitary⟩

/-! ### Layers of parallel generalized Toffoli gates -/

/-- one-qubit layer of a Toffoli layer: `H` on the targets, `X` on the negated qubits. -/
noncomputable def tofU (T : Finset V) (neg : V → Bool) : V → U1 :=
  fun v => if v ∈ T then Hu else if neg v then Xu else 1

lemma tofU_coe (T : Finset V) (neg : V → Bool) (v : V) :
    ((tofU T neg v : U1) : Matrix Bool Bool ℂ) =
      if v ∈ T then Hm else if neg v then Xm else 1 := by
  unfold tofU; split_ifs <;> rfl

def tofLayer (T : Finset V) (S : V → Finset V) (hST : ∀ t ∈ T, Disjoint (S t) T)
    (hSS : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (S t) (S t')) : QACLayer V where
  supp := T.image (fun t => insert t (S t))
  nonempty := by
    intro A hA
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.insert_nonempty _ _
  disjoint := by
    intro A hA B hB hAB
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have htt : t ≠ t' := by rintro rfl; exact hAB rfl
    show Disjoint (insert t (S t)) (insert t' (S t'))
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨?_, ?_, hSS t ht t' ht' htt⟩
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact htt h
      · exact Finset.disjoint_left.mp (hST t' ht') h ht
    · intro h
      exact Finset.disjoint_left.mp (hST t ht) h ht'

lemma tofLayer_matrix (T : Finset V) (S : V → Finset V) (hST : ∀ t ∈ T, Disjoint (S t) T)
    (hSS : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (S t) (S t')) :
    (tofLayer T S hST hSS).matrix =
      Matrix.diagonal fun z => ∏ t ∈ T, (if ∀ v ∈ insert t (S t), z v = true then (-1 : ℂ) else 1) := by
  unfold QACLayer.matrix tofLayer
  congr 1
  funext z
  rw [Finset.prod_image]
  intro t ht t' ht' h
  by_contra hne
  have hmem : t ∈ insert t' (S t') := by
    have : t ∈ insert t (S t) := Finset.mem_insert_self _ _
    simpa only [h] using this
  rcases Finset.mem_insert.mp hmem with h1 | h1
  · exact hne h1
  · exact Finset.disjoint_left.mp (hST t' ht') h1 ht

noncomputable def tofLC (T : Finset V) (S : V → Finset V) (neg : V → Bool)
    (hST : ∀ t ∈ T, Disjoint (S t) T)
    (hSS : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (S t) (S t')) : LC V :=
  ⟨tofU T neg, [(tofU T neg, tofLayer T S hST hSS)]⟩

lemma tofLC_len (T : Finset V) (S : V → Finset V) (neg : V → Bool)
    (hST : ∀ t ∈ T, Disjoint (S t) T)
    (hSS : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (S t) (S t')) :
    (tofLC T S neg hST hSS).pairs.length = 1 := rfl

/-- the classical action of a Toffoli layer -/
def tofMap (T : Finset V) (S : V → Finset V) (neg : V → Bool) (y : V → Bool) : V → Bool :=
  fun v => if v ∈ T then xor (y v) (decide (∀ c ∈ S v, xor (y c) (neg c) = true)) else y v

lemma sum_H (a c s : Bool) :
    ∑ b : Bool, Hm a b * (if s && b then (-1 : ℂ) else 1) * Hm b c =
      if a = xor c s then 1 else 0 := by
  cases a <;> cases c <;> cases s <;>
    simp [Hm] <;> linear_combination (2 : ℂ) * hc_sq

lemma sum_P (a c n : Bool) :
    ∑ b : Bool, (if n then Xm else 1) a b * (if n then Xm else (1 : Matrix Bool Bool ℂ)) b c =
      if a = c then 1 else 0 := by
  cases a <;> cases c <;> cases n <;> simp [Xm, Matrix.one_apply]

lemma tofLC_act (T : Finset V) (S : V → Finset V) (neg : V → Bool)
    (hST : ∀ t ∈ T, Disjoint (S t) T)
    (hSS : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (S t) (S t')) (y : V → Bool) :
    (tofLC T S neg hST hSS).mat *ᵥ basisVec y = basisVec (tofMap T S neg y) := by
  set s : V → Bool := fun v => decide (∀ c ∈ S v, xor (y c) (neg c) = true) with hs
  have hmat : (tofLC T S neg hST hSS).mat =
      tensorLayer (tofU T neg) * (tofLayer T S hST hSS).matrix * tensorLayer (tofU T neg) := by
    simp [tofLC, LC.mat, pm]
  funext x
  rw [hmat]
  simp only [Matrix.mulVec, dotProduct, basisVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [tofLayer_matrix, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, tensorLayer, Matrix.of_apply, tofU_coe]
  -- factorisation of the summand
  set F : V → Bool → ℂ := fun v b =>
    (if v ∈ T then Hm else if neg v then Xm else 1) (x v) b *
      (if v ∈ T ∧ s v = true ∧ b = true then (-1 : ℂ) else 1) *
      (if v ∈ T then Hm else if neg v then Xm else 1) b (y v) with hF
  have hfac : ∀ z : V → Bool,
      (∏ v, (if v ∈ T then Hm else if neg v then Xm else 1) (x v) (z v)) *
        ((∏ t ∈ T, if ∀ v ∈ insert t (S t), z v = true then (-1 : ℂ) else 1) *
          ∏ v, (if v ∈ T then Hm else if neg v then Xm else 1) (z v) (y v)) =
      ∏ v, F v (z v) := by
    intro z
    by_cases hz : ∀ v, v ∉ T → z v = xor (y v) (neg v)
    · have hd : (∏ t ∈ T, if ∀ v ∈ insert t (S t), z v = true then (-1 : ℂ) else 1) =
          ∏ v, (if v ∈ T ∧ s v = true ∧ z v = true then (-1 : ℂ) else 1) := by
        rw [← Fintype.prod_ite_mem T]
        apply Finset.prod_congr rfl
        intro v _
        by_cases hv : v ∈ T
        · have hiff : (∀ w ∈ insert v (S v), z w = true) ↔ (s v = true ∧ z v = true) := by
            rw [Finset.forall_mem_insert]
            have : (∀ c ∈ S v, z c = true) ↔ s v = true := by
              rw [hs]; simp only [decide_eq_true_eq]
              constructor
              · intro h c hc
                have := h c hc
                rwa [hz c (Finset.disjoint_left.mp (hST v hv) hc)] at this
              · intro h c hc
                rw [hz c (Finset.disjoint_left.mp (hST v hv) hc)]
                exact h c hc
            rw [this]; exact and_comm
          simp only [hv, if_true, true_and]
          by_cases h1 : s v = true ∧ z v = true
          · rw [if_pos (hiff.mpr h1), if_pos h1]
          · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]
        · simp [hv]
      rw [hd, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      rw [hF]; ring
    · push_neg at hz
      obtain ⟨v, hvT, hv⟩ := hz
      have h0 : (if v ∈ T then Hm else if neg v then Xm else 1) (z v) (y v) = 0 := by
        rw [if_neg hvT]
        cases hn : neg v <;> cases hzv : z v <;> cases hyv : y v <;>
          simp_all [Xm, Matrix.one_apply]
      have hL : (∏ w, (if w ∈ T then Hm else if neg w then Xm else 1) (z w) (y w)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) h0
      have hR : ∏ w, F w (z w) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        rw [hF]; simp only; rw [h0, mul_zero]
      rw [hL, hR, mul_zero, mul_zero]
  simp only [hfac]
  rw [← Fintype.prod_sum]
  have hsum : ∀ v, ∑ b, F v b = if x v = tofMap T S neg y v then 1 else 0 := by
    intro v
    rw [hF]
    by_cases hv : v ∈ T
    · simp only [hv, if_true, true_and]
      have := sum_H (x v) (y v) (s v)
      simp only [Bool.and_eq_true] at this
      rw [this]
      simp only [tofMap, hv, if_true]
      rfl
    · simp only [hv, if_false, false_and, mul_one]
      simp only [tofMap, hv, if_false]
      exact sum_P (x v) (y v) (neg v)
  simp only [hsum]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h v => congrFun h v⟩

/-! ### Embedding a circuit on `V₁` into `V₁ ⊕ V₂` -/

section Emb

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

def splitE : (V₁ ⊕ V₂ → Bool) ≃ (V₁ → Bool) × (V₂ → Bool) :=
  Equiv.sumArrowEquivProdArrow V₁ V₂ Bool

noncomputable def embM :
    Matrix (V₁ → Bool) (V₁ → Bool) ℂ →* Matrix (V₁ ⊕ V₂ → Bool) (V₁ ⊕ V₂ → Bool) ℂ where
  toFun A := (A ⊗ₖ (1 : Matrix (V₂ → Bool) (V₂ → Bool) ℂ)).submatrix splitE splitE
  map_one' := by
    show ((1 : Matrix (V₁ → Bool) (V₁ → Bool) ℂ) ⊗ₖ (1 : Matrix (V₂ → Bool) (V₂ → Bool) ℂ)).submatrix
      splitE splitE = 1
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  map_mul' A B := by
    show ((A * B) ⊗ₖ (1 : Matrix (V₂ → Bool) (V₂ → Bool) ℂ)).submatrix splitE splitE =
      (A ⊗ₖ (1 : Matrix (V₂ → Bool) (V₂ → Bool) ℂ)).submatrix splitE splitE *
        (B ⊗ₖ (1 : Matrix (V₂ → Bool) (V₂ → Bool) ℂ)).submatrix splitE splitE
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma embM_apply (A : Matrix (V₁ → Bool) (V₁ → Bool) ℂ) (x y : V₁ ⊕ V₂ → Bool) :
    (embM (V₂ := V₂) A) x y = A (fun v => x (Sum.inl v)) (fun v => y (Sum.inl v)) *
      (if (fun w => x (Sum.inr w)) = (fun w => y (Sum.inr w)) then 1 else 0) := by
  simp only [embM, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rfl

def embU (u : V₁ → U1) : V₁ ⊕ V₂ → U1 := Sum.elim u (fun _ => 1)

def embLayer (L : QACLayer V₁) : QACLayer (V₁ ⊕ V₂) where
  supp := L.supp.map ⟨fun S => S.map ⟨Sum.inl, Sum.inl_injective⟩, Finset.map_injective _⟩
  nonempty := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hA
    exact (L.nonempty S hS).map
  disjoint := by
    intro A hA B hB hAB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
    obtain ⟨S', hS', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hB)
    have hne : S ≠ S' := by rintro rfl; exact hAB rfl
    show Disjoint (S.map _) (S'.map _)
    rw [Finset.disjoint_map]
    exact L.disjoint (Finset.mem_coe.mpr hS) (Finset.mem_coe.mpr hS') hne

noncomputable def embLC (c : LC V₁) : LC (V₁ ⊕ V₂) :=
  ⟨embU c.L0, c.pairs.map (fun p => (embU p.1, embLayer p.2))⟩

lemma prod_one_bool {W : Type} [Fintype W] (a b : W → Bool) :
    (∏ w, (1 : Matrix Bool Bool ℂ) (a w) (b w)) = if a = b then 1 else 0 := by
  simp only [Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h v => congrFun h v⟩

lemma tensorLayer_emb (u : V₁ → U1) :
    tensorLayer (embU (V₂ := V₂) u) = embM (tensorLayer u) := by
  ext x y
  rw [embM_apply]
  simp only [tensorLayer, Matrix.of_apply, Fintype.prod_sum_type, embU, Sum.elim_inl,
    Sum.elim_inr, OneMemClass.coe_one]
  rw [prod_one_bool]

lemma layer_emb (L : QACLayer V₁) :
    (embLayer (V₂ := V₂) L).matrix = embM L.matrix := by
  ext x y
  rw [embM_apply]
  simp only [QACLayer.matrix, embLayer, Matrix.diagonal_apply, Finset.prod_map,
    Function.Embedding.coeFn_mk, Finset.forall_mem_map]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases h1 : (fun v => x (Sum.inl v)) = (fun v => y (Sum.inl v))
    · have h2 : (fun w => x (Sum.inr w)) ≠ (fun w => y (Sum.inr w)) := by
        intro h2; apply hxy; funext v
        cases v with
        | inl v => exact congrFun h1 v
        | inr w => exact congrFun h2 w
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma embLC_mat (c : LC V₁) : (embLC (V₂ := V₂) c).mat = embM c.mat := by
  unfold LC.mat embLC
  simp only [map_mul, tensorLayer_emb, List.map_map]
  congr 1
  have : (pm ∘ fun p : (V₁ → U1) × QACLayer V₁ => (embU (V₂ := V₂) p.1, embLayer (V₂ := V₂) p.2)) =
      (embM (V₂ := V₂)) ∘ pm := by
    funext p
    simp only [Function.comp_apply, pm, map_mul, tensorLayer_emb, layer_emb]
  rw [this, ← List.map_map, ← List.map_reverse, map_list_prod]

lemma embLC_len (c : LC V₁) : (embLC (V₂ := V₂) c).pairs.length = c.pairs.length := by
  simp [embLC]

end Emb

/-! ### Reindexing qubits along an equivalence -/

section Re

variable {V' : Type} [Fintype V'] [DecidableEq V']

def reE (σ : V ≃ V') : (V' → Bool) ≃ (V → Bool) :=
  Equiv.arrowCongr σ.symm (Equiv.refl Bool)

lemma reE_apply (σ : V ≃ V') (x : V' → Bool) (v : V) : reE σ x v = x (σ v) := by
  simp [reE, Equiv.arrowCongr_apply]

noncomputable def reM (σ : V ≃ V') :
    Matrix (V → Bool) (V → Bool) ℂ →* Matrix (V' → Bool) (V' → Bool) ℂ where
  toFun A := A.submatrix (reE σ) (reE σ)
  map_one' := Matrix.submatrix_one_equiv _
  map_mul' A B := (Matrix.submatrix_mul_equiv A B _ _ _).symm

def reLayer (σ : V ≃ V') (L : QACLayer V) : QACLayer V' where
  supp := L.supp.map ⟨fun S => S.map σ.toEmbedding, Finset.map_injective _⟩
  nonempty := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hA
    exact (L.nonempty S hS).map
  disjoint := by
    intro A hA B hB hAB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hA)
    obtain ⟨S', hS', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hB)
    have hne : S ≠ S' := by rintro rfl; exact hAB rfl
    show Disjoint (S.map _) (S'.map _)
    rw [Finset.disjoint_map]
    exact L.disjoint (Finset.mem_coe.mpr hS) (Finset.mem_coe.mpr hS') hne

noncomputable def reLC (σ : V ≃ V') (c : LC V) : LC V' :=
  ⟨fun v => c.L0 (σ.symm v), c.pairs.map (fun p => (fun v => p.1 (σ.symm v), reLayer σ p.2))⟩

lemma tensorLayer_re (σ : V ≃ V') (u : V → U1) :
    tensorLayer (fun v => u (σ.symm v)) = reM σ (tensorLayer u) := by
  ext x y
  simp only [reM, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply, tensorLayer,
    Matrix.of_apply, reE_apply]
  exact (Fintype.prod_equiv σ _ _ (fun v => by simp)).symm

lemma layer_re (σ : V ≃ V') (L : QACLayer V) : (reLayer σ L).matrix = reM σ L.matrix := by
  ext x y
  simp only [reM, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply, QACLayer.matrix,
    reLayer, Matrix.diagonal_apply, Finset.prod_map, Function.Embedding.coeFn_mk,
    Finset.forall_mem_map, Equiv.coe_toEmbedding, reE_apply]
  congr 1
  exact propext (reE σ).injective.eq_iff.symm

lemma reLC_mat (σ : V ≃ V') (c : LC V) : (reLC σ c).mat = reM σ c.mat := by
  unfold LC.mat reLC
  simp only [map_mul, tensorLayer_re, List.map_map]
  congr 1
  have : (pm ∘ fun p : (V → U1) × QACLayer V => ((fun v => p.1 (σ.symm v)), reLayer σ p.2)) =
      (reM σ) ∘ pm := by
    funext p
    simp only [Function.comp_apply, pm, map_mul, tensorLayer_re, layer_re]
  rw [this, ← List.map_map, ← List.map_reverse, map_list_prod]

lemma reLC_len (σ : V ≃ V') (c : LC V) : (reLC σ c).pairs.length = c.pairs.length := by
  simp [reLC]

end Re

/-! ### Vector-level facts -/

section Vec

lemma mulVec_basisVec (M : Matrix (V → Bool) (V → Bool) ℂ) (y x : V → Bool) :
    (M *ᵥ basisVec y) x = M x y := by
  simp [Matrix.mulVec, dotProduct, basisVec]

lemma perm_act (M : Matrix (V → Bool) (V → Bool) ℂ) (g : (V → Bool) → (V → Bool))
    (hg : Function.Involutive g) (hM : ∀ y, M *ᵥ basisVec y = basisVec (g y))
    (φ : (V → Bool) → ℂ) (x : V → Bool) : (M *ᵥ φ) x = φ (g x) := by
  have hent : ∀ y, M x y = if y = g x then 1 else 0 := by
    intro y
    rw [← mulVec_basisVec M y x, hM y]
    simp only [basisVec]
    congr 1
    exact propext ⟨fun h => by rw [h, hg y], fun h => by rw [h, hg x]⟩
  simp only [Matrix.mulVec, dotProduct, hent, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma tofMap_invol (T : Finset V) (S : V → Finset V) (neg : V → Bool)
    (hST : ∀ t ∈ T, Disjoint (S t) T) : Function.Involutive (tofMap T S neg) := by
  intro y
  funext v
  unfold tofMap
  by_cases hv : v ∈ T
  · simp only [hv, if_true]
    have : (∀ c ∈ S v, xor (if c ∈ T then xor (y c) (decide (∀ c' ∈ S c, xor (y c') (neg c') = true))
        else y c) (neg c) = true) ↔ (∀ c ∈ S v, xor (y c) (neg c) = true) := by
      constructor
      · intro h c hc
        have := h c hc
        rwa [if_neg (Finset.disjoint_left.mp (hST v hv) hc)] at this
      · intro h c hc
        rw [if_neg (Finset.disjoint_left.mp (hST v hv) hc)]
        exact h c hc
    simp only [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp [hv]

lemma unit_col (U : Matrix (V → Bool) (V → Bool) ℂ) (hU : U ∈ Matrix.unitaryGroup (V → Bool) ℂ)
    (w : V → Bool) : ∑ y, ‖(U *ᵥ basisVec w) y‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) w) w
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  simp only [mulVec_basisVec]
  have h2 : ∀ y, ((‖U y w‖ ^ 2 : ℝ) : ℂ) = star (U y w) * U y w := by
    intro y
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl
  have h3 : ((∑ y, ‖U y w‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    simp only [← Complex.ofReal_pow] at h2 ⊢
    rw [← h]
    exact Finset.sum_congr rfl (fun y _ => h2 y)
  exact_mod_cast h3

lemma LC_unitary (c : LC V) : c.mat ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [← LC.toQAC_matrix]; exact circuit_unitary _

end Vec

section Cfg

variable {ι : Type} [Fintype ι]

lemma inConfig_inp (inp : ι ↪ V) (x : ι → Bool) (i : ι) : inConfig inp x (inp i) = x i := by
  unfold inConfig
  have h : ∃ i', inp i' = inp i := ⟨i, rfl⟩
  simp only [h, dif_pos]
  congr 1
  exact inp.injective h.choose_spec

lemma inConfig_not (inp : ι ↪ V) (x : ι → Bool) (v : V) (h : ∀ i, inp i ≠ v) :
    inConfig inp x v = false := by
  unfold inConfig
  have h' : ¬ ∃ i, inp i = v := fun ⟨i, hi⟩ => h i hi
  simp only [h', dif_neg, not_false_eq_true]

lemma inConfig_inl {W : Type} [Fintype W] [DecidableEq W] (inp : ι ↪ V) (x : ι → Bool) :
    inConfig (inp.trans ⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ V ⊕ W) x =
      Sum.elim (inConfig inp x) (fun _ => false) := by
  funext v
  cases v with
  | inl u =>
    by_cases h : ∃ i, inp i = u
    · obtain ⟨i, rfl⟩ := h
      have := inConfig_inp (inp.trans ⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ V ⊕ W) x i
      simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] at this
      rw [this, Sum.elim_inl, inConfig_inp]
    · push_neg at h
      rw [inConfig_not, Sum.elim_inl, inConfig_not _ _ _ h]
      intro i hi
      simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Sum.inl.injEq] at hi
      exact h i hi
  | inr w =>
    rw [inConfig_not, Sum.elim_inr]
    intro i hi
    simp at hi

lemma inConfig_equiv {V' : Type} [Fintype V'] [DecidableEq V'] (inp : ι ↪ V) (σ : V ≃ V')
    (x : ι → Bool) :
    inConfig (inp.trans σ.toEmbedding) x = fun v' => inConfig inp x (σ.symm v') := by
  funext v'
  by_cases h : ∃ i, inp i = σ.symm v'
  · obtain ⟨i, hi⟩ := h
    have hv : v' = σ (inp i) := by rw [hi, Equiv.apply_symm_apply]
    subst hv
    have := inConfig_inp (inp.trans σ.toEmbedding) x i
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
    rw [this, Equiv.symm_apply_apply, inConfig_inp]
  · push_neg at h
    rw [inConfig_not _ _ _ h]
    apply inConfig_not
    intro i hi
    apply h i
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi
    rw [← hi, Equiv.symm_apply_apply]

end Cfg

/-! ### Transfer of measurement probabilities -/

section Transfer

lemma probOut_re {V' : Type} [Fintype V'] [DecidableEq V'] (σ : V ≃ V')
    (A : Matrix (V → Bool) (V → Bool) ℂ) (o : V) (z : V → Bool) (b : Bool) :
    probOut (reM σ A) (σ o) (basisVec (fun v' => z (σ.symm v'))) b = probOut A o (basisVec z) b := by
  unfold probOut
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [mulVec_basisVec]
  have hz : reE σ (fun v' => z (σ.symm v')) = z := by
    funext v; rw [reE_apply, Equiv.symm_apply_apply]
  have h1 : ∀ y' : V' → Bool, (reM σ A) y' (fun v' => z (σ.symm v')) = A (reE σ y') z := by
    intro y'
    simp only [reM, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply, hz]
  simp only [h1]
  have h2 : ∀ y' : V' → Bool, y' (σ o) = (reE σ y') o := fun y' => (reE_apply σ y' o).symm
  simp only [h2]
  exact Equiv.sum_comp (reE σ) (fun y => if y o = b then ‖A y z‖ ^ 2 else 0)

lemma QAC_cast_matrix {d d' : ℕ} (h : d = d') (C : QACCircuit V d) :
    (h ▸ C).matrix = C.matrix := by
  subst h; rfl

end Transfer

/-! ### The circuit of Lemma 22 -/

section Main

abbrev WW (n : ℕ) := Option (Fin 3 × Fin n)
abbrev VV (q n : ℕ) := Fin q ⊕ WW n

def aq {q n : ℕ} (i : Fin n) : VV q n := Sum.inr (some (0, i))
def bq {q n : ℕ} (i : Fin n) : VV q n := Sum.inr (some (1, i))
def cq {q n : ℕ} (i : Fin n) : VV q n := Sum.inr (some (2, i))
def oq {q n : ℕ} : VV q n := Sum.inr none

variable {q n M : ℕ}

def inS (inp : Fin M × Fin n ↪ Fin q) (i : Fin n) : Finset (VV q n) :=
  Finset.univ.image (fun j : Fin M => (Sum.inl (inp (j, i)) : VV q n))

def SAB (inp : Fin M × Fin n ↪ Fin q) : VV q n → Finset (VV q n)
  | Sum.inr (some (_, i)) => inS inp i
  | _ => ∅

def TA : Finset (VV q n) := Finset.univ.image (fun i => aq i)
def TB : Finset (VV q n) := Finset.univ.image (fun i => bq i)
def TC : Finset (VV q n) := Finset.univ.image (fun i => cq i)
def TF : Finset (VV q n) := {oq}

def SC : VV q n → Finset (VV q n)
  | Sum.inr (some (_, i)) => {aq i, bq i}
  | _ => ∅

def SF (out : Fin q) : VV q n → Finset (VV q n) :=
  fun _ => insert (Sum.inl out) (Finset.univ.image (fun i => cq i))

def negA : VV q n → Bool := fun _ => false
def negB : VV q n → Bool := fun v => Sum.elim (fun _ => true) (fun _ => false) v
def negC : VV q n → Bool
  | Sum.inr (some (k, _)) => decide (k ≠ 2)
  | _ => false
def negF : VV q n → Bool
  | Sum.inr (some (k, _)) => decide (k = 2)
  | _ => false

lemma mem_TA (v : VV q n) : v ∈ (TA : Finset (VV q n)) ↔ ∃ i, v = aq i := by
  simp [TA, eq_comm]
lemma mem_TB (v : VV q n) : v ∈ (TB : Finset (VV q n)) ↔ ∃ i, v = bq i := by
  simp [TB, eq_comm]
lemma mem_TC (v : VV q n) : v ∈ (TC : Finset (VV q n)) ↔ ∃ i, v = cq i := by
  simp [TC, eq_comm]

lemma hSTA (inp : Fin M × Fin n ↪ Fin q) :
    ∀ t ∈ (TA : Finset (VV q n)), Disjoint (SAB inp t) TA := by
  intro t ht
  obtain ⟨i, rfl⟩ := (mem_TA t).mp ht
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨i', h⟩ := (mem_TA _).mp hb
  simp [aq] at h

lemma hSSA (inp : Fin M × Fin n ↪ Fin q) :
    ∀ t ∈ (TA : Finset (VV q n)), ∀ t' ∈ (TA : Finset (VV q n)), t ≠ t' →
      Disjoint (SAB inp t) (SAB inp t') := by
  intro t ht t' ht' hne
  obtain ⟨i, rfl⟩ := (mem_TA t).mp ht
  obtain ⟨i', rfl⟩ := (mem_TA t').mp ht'
  have hii : i ≠ i' := by rintro rfl; exact hne rfl
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j', -, h⟩ := Finset.mem_image.mp hb
  simp only [Sum.inl.injEq] at h
  have := inp.injective h
  simp only [Prod.mk.injEq] at this
  exact hii this.2.symm

lemma hSTB (inp : Fin M × Fin n ↪ Fin q) :
    ∀ t ∈ (TB : Finset (VV q n)), Disjoint (SAB inp t) TB := by
  intro t ht
  obtain ⟨i, rfl⟩ := (mem_TB t).mp ht
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨i', h⟩ := (mem_TB _).mp hb
  simp [bq] at h

lemma hSSB (inp : Fin M × Fin n ↪ Fin q) :
    ∀ t ∈ (TB : Finset (VV q n)), ∀ t' ∈ (TB : Finset (VV q n)), t ≠ t' →
      Disjoint (SAB inp t) (SAB inp t') := by
  intro t ht t' ht' hne
  obtain ⟨i, rfl⟩ := (mem_TB t).mp ht
  obtain ⟨i', rfl⟩ := (mem_TB t').mp ht'
  have hii : i ≠ i' := by rintro rfl; exact hne rfl
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j', -, h⟩ := Finset.mem_image.mp hb
  simp only [Sum.inl.injEq] at h
  have := inp.injective h
  simp only [Prod.mk.injEq] at this
  exact hii this.2.symm

lemma hSTC : ∀ t ∈ (TC : Finset (VV q n)), Disjoint (SC t) TC := by
  intro t ht
  obtain ⟨i, rfl⟩ := (mem_TC t).mp ht
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i', h⟩ := (mem_TC _).mp hb
  simp only [SC, cq, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> simp [aq, bq, cq] at h

lemma hSSC : ∀ t ∈ (TC : Finset (VV q n)), ∀ t' ∈ (TC : Finset (VV q n)), t ≠ t' →
      Disjoint (SC t) (SC t') := by
  intro t ht t' ht' hne
  obtain ⟨i, rfl⟩ := (mem_TC t).mp ht
  obtain ⟨i', rfl⟩ := (mem_TC t').mp ht'
  have hii : i ≠ i' := by rintro rfl; exact hne rfl
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [SC, cq, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp [aq, bq] at h <;> exact hii h

lemma hSTF (out : Fin q) : ∀ t ∈ (TF : Finset (VV q n)), Disjoint (SF out t) TF := by
  intro t _
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [TF, Finset.mem_singleton] at hb
  subst hb
  simp [SF, oq, cq] at ha

lemma hSSF (out : Fin q) : ∀ t ∈ (TF : Finset (VV q n)), ∀ t' ∈ (TF : Finset (VV q n)), t ≠ t' →
      Disjoint (SF out t) (SF out t') := by
  intro t ht t' ht' hne
  simp only [TF, Finset.mem_singleton] at ht ht'
  exact absurd (ht.trans ht'.symm) hne

noncomputable def fullLC {D : ℕ} (inp : Fin M × Fin n ↪ Fin q) (out : Fin q)
    (C : QACCircuit (Fin q) D) : LC (VV q n) :=
  compL (tofLC TF (SF out) negF (hSTF out) (hSSF out))
    (compL (embLC (ofQAC C))
      (compL (tofLC TC SC negC hSTC hSSC)
        (compL (tofLC TB (SAB inp) negB (hSTB inp) (hSSB inp))
          (tofLC TA (SAB inp) negA (hSTA inp) (hSSA inp)))))

lemma fullLC_len {D : ℕ} (inp : Fin M × Fin n ↪ Fin q) (out : Fin q)
    (C : QACCircuit (Fin q) D) : (fullLC inp out C).pairs.length = D + 8 := by
  simp only [fullLC, compL_len, tofLC_len, embLC_len, ofQAC_len]
  ring

end Main

/-! ### Semantics of the circuit -/

section Sem

variable {q n M : ℕ}

noncomputable def z0 (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) : VV q n → Bool :=
  Sum.elim (inConfig inp (blocks X)) (fun _ => false)

noncomputable def z1 (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) : VV q n → Bool :=
  tofMap TA (SAB inp) negA (z0 inp X)
noncomputable def z2 (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) : VV q n → Bool :=
  tofMap TB (SAB inp) negB (z1 inp X)
noncomputable def z3 (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) : VV q n → Bool :=
  tofMap TC SC negC (z2 inp X)

lemma notTA_inl (u : Fin q) : (Sum.inl u : VV q n) ∉ (TA : Finset (VV q n)) := by simp [mem_TA, aq]
lemma notTB_inl (u : Fin q) : (Sum.inl u : VV q n) ∉ (TB : Finset (VV q n)) := by simp [mem_TB, bq]
lemma notTC_inl (u : Fin q) : (Sum.inl u : VV q n) ∉ (TC : Finset (VV q n)) := by simp [mem_TC, cq]
lemma notTA_o : (oq : VV q n) ∉ (TA : Finset (VV q n)) := by simp [mem_TA, aq, oq]
lemma notTB_o : (oq : VV q n) ∉ (TB : Finset (VV q n)) := by simp [mem_TB, bq, oq]
lemma notTC_o : (oq : VV q n) ∉ (TC : Finset (VV q n)) := by simp [mem_TC, cq, oq]
lemma notTA_c (i : Fin n) : (cq i : VV q n) ∉ (TA : Finset (VV q n)) := by simp [mem_TA, aq, cq]
lemma notTB_c (i : Fin n) : (cq i : VV q n) ∉ (TB : Finset (VV q n)) := by simp [mem_TB, bq, cq]
lemma inTC_c (i : Fin n) : (cq i : VV q n) ∈ (TC : Finset (VV q n)) := (mem_TC _).mpr ⟨i, rfl⟩
lemma notTB_a (i : Fin n) : (aq i : VV q n) ∉ (TB : Finset (VV q n)) := by simp [mem_TB, aq, bq]
lemma inTA_a (i : Fin n) : (aq i : VV q n) ∈ (TA : Finset (VV q n)) := (mem_TA _).mpr ⟨i, rfl⟩
lemma notTA_b (i : Fin n) : (bq i : VV q n) ∉ (TA : Finset (VV q n)) := by simp [mem_TA, aq, bq]
lemma inTB_b (i : Fin n) : (bq i : VV q n) ∈ (TB : Finset (VV q n)) := (mem_TB _).mpr ⟨i, rfl⟩

lemma tofMap_not {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) (S : V → Finset V)
    (neg : V → Bool) (y : V → Bool) (v : V) (h : v ∉ T) : tofMap T S neg y v = y v := by
  simp [tofMap, h]

lemma tofMap_in {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) (S : V → Finset V)
    (neg : V → Bool) (y : V → Bool) (v : V) (h : v ∈ T) :
    tofMap T S neg y v = xor (y v) (decide (∀ c ∈ S v, xor (y c) (neg c) = true)) := by
  simp [tofMap, h]

lemma z3_inl (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) (u : Fin q) :
    z3 inp X (Sum.inl u) = inConfig inp (blocks X) u := by
  simp only [z3, z2, z1, tofMap_not _ _ _ _ _ (notTC_inl u), tofMap_not _ _ _ _ _ (notTB_inl u),
    tofMap_not _ _ _ _ _ (notTA_inl u)]
  rfl

lemma z3_o (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) :
    z3 inp X oq = false := by
  simp only [z3, z2, z1, tofMap_not _ _ _ _ _ notTC_o, tofMap_not _ _ _ _ _ notTB_o,
    tofMap_not _ _ _ _ _ notTA_o]
  rfl

lemma z1_inl (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) (j : Fin M) (i : Fin n) :
    z1 inp X (Sum.inl (inp (j, i))) = X j i := by
  rw [z1, tofMap_not _ _ _ _ _ (notTA_inl _)]
  simp only [z0, Sum.elim_inl]
  rw [inConfig_inp]; rfl

lemma z2_a (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) (i : Fin n) :
    z2 inp X (aq i) = decide (∀ j, X j i = true) := by
  rw [z2, tofMap_not _ _ _ _ _ (notTB_a i), z1, tofMap_in _ _ _ _ _ (inTA_a i)]
  have h0 : z0 inp X (aq i) = false := rfl
  rw [h0, Bool.false_xor]
  congr 1
  simp only [SAB, aq, inS, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, negA, Bool.xor_false, z0, Sum.elim_inl]
  simp only [inConfig_inp]
  rfl

lemma z2_b (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) (i : Fin n) :
    z2 inp X (bq i) = decide (∀ j, X j i = false) := by
  rw [z2, tofMap_in _ _ _ _ _ (inTB_b i)]
  have h0 : z1 inp X (bq i) = false := by
    rw [z1, tofMap_not _ _ _ _ _ (notTA_b i)]; rfl
  rw [h0, Bool.false_xor]
  congr 1
  simp only [SAB, bq, inS, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, negB, Sum.elim_inl, Bool.xor_true, Bool.not_eq_true']
  simp only [z1_inl]

lemma z3_c (inp : Fin M × Fin n ↪ Fin q) (X : Fin M → Fin n → Bool) (i : Fin n) :
    z3 inp X (cq i) = false ↔ ((∀ j, X j i = true) ∨ (∀ j, X j i = false)) := by
  rw [z3, tofMap_in _ _ _ _ _ (inTC_c i)]
  have h0 : z2 inp X (cq i) = false := by
    rw [z2, tofMap_not _ _ _ _ _ (notTB_c i), z1, tofMap_not _ _ _ _ _ (notTA_c i)]; rfl
  rw [h0, Bool.false_xor]
  simp only [SC, cq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  have ha : negC (aq i : VV q n) = true := by simp [negC, aq]
  have hb : negC (bq i : VV q n) = true := by simp [negC, bq]
  rw [ha, hb, z2_a, z2_b]
  simp only [Bool.xor_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_and_or, not_not]

lemma allEq_iff (X : Fin M → Fin n → Bool) :
    (∀ j j', X j = X j') ↔ ∀ i, ((∀ j, X j i = true) ∨ (∀ j, X j i = false)) := by
  constructor
  · intro h i
    by_cases hj : ∃ j, X j i = true
    · obtain ⟨j₀, hj₀⟩ := hj
      left; intro j; rw [h j j₀]; exact hj₀
    · push_neg at hj
      right; intro j; simpa using hj j
  · intro h j j'
    funext i
    rcases h i with h1 | h1
    · rw [h1 j, h1 j']
    · rw [h1 j, h1 j']

end Sem

/-! ### Final measurement -/

section Final

variable {q n M : ℕ}

lemma gF_o (out : Fin q) (x : VV q n → Bool) :
    tofMap TF (SF out) negF x oq =
      xor (x oq) (decide (x (Sum.inl out) = true ∧ ∀ i, x (cq i) = false)) := by
  rw [tofMap_in _ _ _ _ _ (by simp [TF])]
  congr 2
  simp only [SF, Finset.forall_mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  have h1 : negF (Sum.inl out : VV q n) = false := rfl
  have h2 : ∀ i : Fin n, negF (cq i : VV q n) = true := fun i => by simp [negF, cq]
  simp only [h1, h2, Bool.xor_false, Bool.xor_true, Bool.not_eq_true']

lemma sum_final (out : Fin q) (ψ : (Fin q → Bool) → ℂ) (r : WW n → Bool) (hr : r none = false)
    (b : Bool) :
    ∑ x ∈ Finset.univ.filter (fun x : VV q n → Bool => x oq = b),
      ‖ψ (fun u => tofMap TF (SF out) negF x (Sum.inl u)) *
        (if (fun w => tofMap TF (SF out) negF x (Sum.inr w)) = r then 1 else 0)‖ ^ 2 =
    ∑ u ∈ Finset.univ.filter
        (fun u : Fin q → Bool => (u out && decide (∀ i, r (some (2, i)) = false)) = b),
      ‖ψ u‖ ^ 2 := by
  have hinv : Function.Involutive (tofMap TF (SF out) negF : (VV q n → Bool) → (VV q n → Bool)) :=
    tofMap_invol _ _ _ (hSTF out)
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp hinv.toPerm]
  simp only [Function.Involutive.coe_toPerm, hinv _]
  rw [← Equiv.sum_comp (splitE (V₁ := Fin q) (V₂ := WW n)).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single r]
  · have hj1 : (fun w => (splitE (V₁ := Fin q) (V₂ := WW n)).symm (u, r) (Sum.inr w)) = r := rfl
    have hj2 : (fun a => (splitE (V₁ := Fin q) (V₂ := WW n)).symm (u, r) (Sum.inl a)) = u := rfl
    simp only [hj1, hj2, if_true, mul_one]
    rw [gF_o]
    have h3 : (splitE (V₁ := Fin q) (V₂ := WW n)).symm (u, r) oq = false := hr
    have h4 : (splitE (V₁ := Fin q) (V₂ := WW n)).symm (u, r) (Sum.inl out) = u out := rfl
    have h5 : ∀ i, (splitE (V₁ := Fin q) (V₂ := WW n)).symm (u, r) (cq i) = r (some (2, i)) :=
      fun i => rfl
    simp only [h3, h4, h5, Bool.false_xor, Bool.decide_and, Bool.decide_eq_true]
  · intro w _ hw
    have hj1 : (fun w' => (splitE (V₁ := Fin q) (V₂ := WW n)).symm (u, w) (Sum.inr w')) = w := rfl
    simp only [hj1, if_neg hw, mul_zero, norm_zero]
    simp
  · intro h; exact absurd (Finset.mem_univ r) h

lemma final_prob {D : ℕ} (inp : Fin M × Fin n ↪ Fin q) (out : Fin q) (C : QACCircuit (Fin q) D)
    (X : Fin M → Fin n → Bool) (b : Bool) :
    probOut (fullLC inp out C).mat oq (basisVec (z0 inp X)) b =
      ∑ u ∈ Finset.univ.filter (fun u : Fin q → Bool =>
        (u out && decide (∀ i, z3 inp X (cq i) = false)) = b),
        ‖(C.matrix *ᵥ basisVec (inConfig inp (blocks X))) u‖ ^ 2 := by
  unfold probOut
  have hmat : (fullLC inp out C).mat = (tofLC TF (SF out) negF (hSTF out) (hSSF out)).mat *
      (embM C.matrix * ((tofLC TC SC negC hSTC hSSC).mat *
        ((tofLC TB (SAB inp) negB (hSTB inp) (hSSB inp)).mat *
          (tofLC TA (SAB inp) negA (hSTA inp) (hSSA inp)).mat))) := by
    simp only [fullLC, compL_mat, embLC_mat, ofQAC_mat]
  rw [hmat]
  simp only [← Matrix.mulVec_mulVec]
  rw [tofLC_act, tofLC_act, tofLC_act]
  change ∑ x ∈ _, ‖((tofLC TF (SF out) negF (hSTF out) (hSSF out)).mat *ᵥ
    (embM C.matrix *ᵥ basisVec (z3 inp X))) x‖ ^ 2 = _
  set ψ := C.matrix *ᵥ basisVec (inConfig inp (blocks X)) with hψ
  have hφ : embM C.matrix *ᵥ basisVec (z3 inp X) = fun y : VV q n → Bool =>
      ψ (fun u => y (Sum.inl u)) *
        (if (fun w => y (Sum.inr w)) = (fun w => z3 inp X (Sum.inr w)) then 1 else 0) := by
    funext y
    rw [mulVec_basisVec, embM_apply, hψ, mulVec_basisVec]
    congr 2
    funext u
    exact z3_inl inp X u
  rw [hφ]
  have hinv : Function.Involutive (tofMap TF (SF out) negF : (VV q n → Bool) → (VV q n → Bool)) :=
    tofMap_invol _ _ _ (hSTF out)
  simp only [perm_act _ _ hinv (tofLC_act TF (SF out) negF (hSTF out) (hSSF out))]
  exact sum_final out ψ (fun w => z3 inp X (Sum.inr w)) (z3_o inp X) b

end Final

end L22

open L22 in
/-- **Lemma 22** (arXiv:2601.03243v1, p. 17). If `f` is computed by constant-depth polynomial-size QAC
circuits from `m ≤ poly(n)` identical input copies with error `ε`, then the lift `f^{↑m}` of
Eq. (5) (`f(x^{(1)})` if all `m` blocks agree, `0` otherwise) is computed by constant-depth
polynomial-size QAC circuits with error `ε` on every input of `m` blocks. -/
theorem solution (f : (n : ℕ) → (Fin n → Bool) → Bool) (m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hm : ∃ K : ℕ, ∀ n, 1 ≤ m n ∧ m n ≤ K * (n + 1) ^ K)
    (hf : ∃ D K : ℕ, ∀ n : ℕ,
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          1 - ε n ≤ outputProb C inp out (copies (m n) x) (f n x)) :
    ∃ D K : ℕ, ∀ n : ℕ,
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ X : Fin (m n) → Fin n → Bool,
          1 - ε n ≤ outputProb C inp out (blocks X) (lift (f n) X) := by
  obtain ⟨K0, hK0⟩ := hm
  obtain ⟨D, K, hf⟩ := hf
  refine ⟨D + 8, K + 4, fun n => ?_⟩
  obtain ⟨q, C, inp, out, hq, hC⟩ := hf n
  have hε : 0 ≤ ε n := by
    have h1 := hC (fun _ => false)
    have h2 : outputProb C inp out (copies (m n) (fun _ => false)) (f n (fun _ => false)) ≤ 1 := by
      unfold outputProb probOut
      calc _ ≤ ∑ y, ‖(C.matrix *ᵥ inState inp (copies (m n) fun _ => false)) y‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
        _ = 1 := unit_col _ (circuit_unitary C) _
    linarith
  set σ : VV q n ≃ Fin (Fintype.card (VV q n)) := Fintype.equivFin (VV q n) with hσ
  have hlen : (reLC σ (fullLC inp out C)).pairs.length = D + 8 := by
    rw [reLC_len, fullLC_len]
  refine ⟨Fintype.card (VV q n), hlen ▸ (reLC σ (fullLC inp out C)).toQAC,
    (inp.trans ⟨Sum.inl, Sum.inl_injective⟩).trans σ.toEmbedding, σ oq, ?_, ?_⟩
  · have hcard : Fintype.card (VV q n) = q + (3 * n + 1) := by
      simp [VV, WW, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (n + 1) ^ K ≤ (n + 1) ^ (K + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : n + 1 ≤ (n + 1) ^ (K + 4) := Nat.le_self_pow (by omega) _
    have h3 : K * (n + 1) ^ K ≤ K * (n + 1) ^ (K + 4) := Nat.mul_le_mul_left K h1
    nlinarith
  · intro X
    have hm1 : 1 ≤ m n := (hK0 n).1
    unfold outputProb inState
    rw [QAC_cast_matrix, LC.toQAC_matrix, reLC_mat, inConfig_equiv, inConfig_inl]
    rw [show (fun v' => Sum.elim (inConfig inp (blocks X)) (fun _ => false) (σ.symm v')) =
      (fun v' => z0 inp X (σ.symm v')) from rfl]
    rw [probOut_re σ (fullLC inp out C).mat oq (z0 inp X), final_prob]
    by_cases hE : ∀ i, z3 inp X (cq i) = false
    · have hAll : ∀ j j', X j = X j' := (allEq_iff X).mpr (fun i => (z3_c inp X i).mp (hE i))
      set x₀ := X ⟨0, hm1⟩ with hx₀
      have hblk : blocks X = copies (m n) x₀ := by
        funext p
        simp only [blocks, copies, hx₀]
        rw [hAll p.1 ⟨0, hm1⟩]
      have hX : ∀ j, X j = x₀ := fun j => by rw [hx₀]; exact hAll j ⟨0, hm1⟩
      have hlift : lift (f n) X = f n x₀ := by
        unfold lift
        by_cases hfx : f n x₀ = true
        · rw [hfx]; exact decide_eq_true ⟨hAll, ⟨0, hm1⟩, by rw [hX]; exact hfx⟩
        · rw [Bool.not_eq_true] at hfx
          rw [hfx]
          exact decide_eq_false (fun ⟨_, j, hj⟩ => by rw [hX j, hfx] at hj; exact Bool.false_ne_true hj)
      have hd : decide (∀ i, z3 inp X (cq i) = false) = true := decide_eq_true hE
      simp only [hd, Bool.and_true]
      rw [hlift, hblk]
      have := hC x₀
      unfold outputProb probOut inState at this
      exact this
    · have hNE : ¬ ∀ j j', X j = X j' := by
        intro h
        exact hE (fun i => (z3_c inp X i).mpr ((allEq_iff X).mp h i))
      have hlift : lift (f n) X = false := by
        unfold lift
        simp only [decide_eq_false_iff_not, not_and]
        intro h; exact absurd h hNE
      have hd : decide (∀ i, z3 inp X (cq i) = false) = false := decide_eq_false hE
      simp only [hd, Bool.and_false, hlift, Finset.filter_true, if_true]
      rw [unit_col _ (circuit_unitary C)]
      linarith
