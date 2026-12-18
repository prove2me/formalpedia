-- Prove2me | solution 1 for P06_ProjectiveCoordinateRoot
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:21:51.90532+00:00
-- url     : https://prove2.me/submissions/c6d9d6f3-b241-4fe1-8e79-411f36a4f6ce

import Definitions.hex_08.hex_8f.Def_P06ProjectiveCoordinates

namespace P06TwoTreeCircuit

namespace Instruction

end Instruction

namespace OrderedProgram

theorem run_substitute_prefix {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    {r m : ℕ} (replacements : OrderedProgram τ C r) (outputs : σ → Fin r)
    (source : OrderedProgram σ C m) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin r,
      run (substituteProgram replacements outputs source) coeff ρ
        (Fin.castAdd m i) = run replacements coeff ρ i := by
  induction source with
  | nil => intro i; simp [substituteProgram]
  | @snoc k source op ih =>
      intro i
      have hidx : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
        apply Fin.ext
        rfl
      rw [hidx]
      simp [substituteProgram, run, Fin.lastCases_castSucc, ih]

theorem run_substitute {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    {r m : ℕ} (replacements : OrderedProgram τ C r) (outputs : σ → Fin r)
    (source : OrderedProgram σ C m) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin m,
      run (substituteProgram replacements outputs source) coeff ρ
        (Fin.natAdd r i) =
      run source coeff (fun s => run replacements coeff ρ (outputs s)) i := by
  induction source with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k source op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op with
        | input s =>
            simp [substituteProgram, substituteInstruction, run,
              run_substitute_prefix]
        | wire a =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
        | constant c =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last]
        | add a b =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
        | mul a b =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
      · intro j
        simp only [substituteProgram, substituteInstruction, run, Fin.natAdd_castSucc,
          Fin.lastCases_castSucc, ih]

theorem run_append {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (p : OrderedProgram σ C n) (q : OrderedProgram σ C m)
    (coeff : C →+* R) (ρ : σ → R) :
    ∀ i : Fin m,
      run (append p q) coeff ρ (Fin.natAdd n i) = run q coeff ρ i := by
  induction q with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k q op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op <;>
          simp [append, run, Instruction.shift, Fin.natAdd_last, ih]
      · intro j
        cases op <;>
          simp only [append, run, Instruction.shift, Fin.natAdd_castSucc,
            Fin.lastCases_castSucc, ih]

theorem run_append_prefix {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (p : OrderedProgram σ C n) (q : OrderedProgram σ C m)
    (coeff : C →+* R) (ρ : σ → R) :
    ∀ i : Fin n,
      run (append p q) coeff ρ (Fin.castAdd m i) = run p coeff ρ i := by
  induction q with
  | nil => intro i; simp [append]
  | @snoc k q op ih =>
      intro i
      have hidx : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
        apply Fin.ext
        rfl
      rw [hidx]
      simp [append, run, Fin.lastCases_castSucc, ih]

end OrderedProgram

namespace FiniteDAG

end FiniteDAG

theorem packFamily_size {τ C : Type} (k : ℕ) (family : Fin k → FiniteDAG τ C) :
    (packFamily k family).size = familyNodeCount k family := by
  induction k with
  | zero => rfl
  | succ k ih => simp [packFamily, familyNodeCount, ih]

theorem packFamily_eval {τ C R : Type} [CommSemiring C] [CommSemiring R]
    (k : ℕ) (family : Fin k → FiniteDAG τ C) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin k,
      OrderedProgram.run (packFamily k family).nodes coeff ρ
        ((packFamily k family).output i) =
      FiniteDAG.eval (family i) coeff ρ := by
  induction k generalizing coeff ρ with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · simp only [packFamily, Fin.lastCases_last]
        exact OrderedProgram.run_append
          (packFamily k (fun i => family i.castSucc)).nodes
          (family (Fin.last k)).nodes coeff ρ (family (Fin.last k)).output
      · intro j
        simp only [packFamily, Fin.lastCases_castSucc]
        rw [OrderedProgram.run_append_prefix]
        exact ih (fun i => family i.castSucc) coeff ρ j

end P06TwoTreeCircuit

namespace P06SubfieldNormCircuit

open P06TwoTreeCircuit Module

namespace CoordinateSystem

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {e : ℕ} (D : CoordinateSystem K E e)

/-- Convert the product of two field elements into the finite coordinate
convolution specified by the multiplication table. -/
theorem coord_mul (x y : E) (k : Fin e) :
    D.coord (x * y) k =
      ∑ i : Fin e, ∑ j : Fin e,
        D.coord x i * D.coord y j * D.multiplication i j k := by
  let g : Fin e → K → E := fun i xi =>
    (D.basis.repr y).sum fun j yj =>
      xi • yj • LinearMap.mul K E (D.basis i) (D.basis j)
  have hbilin := LinearMap.sum_repr_mul_repr_mul
    (b₁' := D.basis) (b₂' := D.basis) (B := LinearMap.mul K E) x y
  have houter :
      (D.basis.repr x).sum g = ∑ i : Fin e, g i (D.basis.repr x i) :=
    Finsupp.sum_fintype _ _ (by intro i; simp [g])
  have hinner (i : Fin e) :
      g i (D.basis.repr x i) =
        ∑ j : Fin e, D.basis.repr x i • D.basis.repr y j •
          LinearMap.mul K E (D.basis i) (D.basis j) :=
    Finsupp.sum_fintype _ _ (by intro j; simp)
  have hbilinFinite :
      (∑ i : Fin e, ∑ j : Fin e,
        D.basis.repr x i • D.basis.repr y j •
          LinearMap.mul K E (D.basis i) (D.basis j)) = x * y := by
    calc
      _ = ∑ i : Fin e, g i (D.basis.repr x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hinner i).symm
      _ = (D.basis.repr x).sum g := houter.symm
      _ = x * y := by simpa [g, LinearMap.mul_apply'] using hbilin
  have hcoord := congrArg (D.basis.coord k) hbilinFinite
  simp only [map_sum, map_smul] at hcoord
  have htab (i j : Fin e) :
      D.basis.coord k (LinearMap.mul K E (D.basis i) (D.basis j)) =
        D.multiplication i j k := by
    change D.basis.repr (D.basis i * D.basis j) k = _
    exact D.multiplication_spec i j k
  simp_rw [htab, smul_eq_mul] at hcoord
  simpa [coord, Basis.coord, mul_assoc] using hcoord.symm

end CoordinateSystem

/-- A one-node input DAG. -/
theorem constantDAG_eval {σ K : Type} [CommSemiring K]
    (c : K) (ρ : σ → K) :
    (constantDAG c).eval (RingHom.id K) ρ = c := by
  change OrderedProgram.run (constantDAG c).nodes (RingHom.id K) ρ
    (Fin.last 0) = c
  simp only [constantDAG, OrderedProgram.run, Fin.lastCases_last]
  simp

theorem addDAG_size {σ K : Type} [CommSemiring K]
    (p q : FiniteDAG σ K) : (addDAG p q).size = p.size + q.size + 1 := rfl

theorem addDAG_eval {σ K R : Type} [CommSemiring K] [CommSemiring R]
    (p q : FiniteDAG σ K) (coeff : K →+* R) (ρ : σ → R) :
    (addDAG p q).eval coeff ρ = p.eval coeff ρ + q.eval coeff ρ := by
  simp [addDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
    OrderedProgram.run_append_prefix, OrderedProgram.run_append]

theorem coordinatePairList_length (e : ℕ) :
    (coordinatePairList e).length = e * e := by
  simp [coordinatePairList, coordinatePairFinset]

theorem list_map_sum_toList {α K : Type} [DecidableEq α] [AddCommMonoid K]
    (s : Finset α) (f : α → K) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hp : (insert a s).toList.Perm (a :: s.toList) :=
        Finset.toList_insert ha
      calc
        ((insert a s).toList.map f).sum = ((a :: s.toList).map f).sum :=
          (hp.map f).sum_eq
        _ = f a + ∑ x ∈ s, f x := by simp [ih]
        _ = ∑ x ∈ insert a s, f x := by simp [ha]

theorem coordinatePairList_sum {K : Type} [AddCommMonoid K] (e : ℕ)
    (f : Fin e × Fin e → K) :
    ((coordinatePairList e).map f).sum =
      ∑ p ∈ coordinatePairFinset e, f p := by
  classical
  exact list_map_sum_toList (coordinatePairFinset e) f

theorem multiplicationTermDAG_size {K : Type} [CommSemiring K] {e : ℕ}
    (a b : Fin e) (c : K) :
    (multiplicationTermDAG a b c).size = 5 := rfl

theorem coordinatePairList_sum_eq_nested {K : Type} [AddCommMonoid K] (e : ℕ)
    (f : Fin e → Fin e → K) :
    ((coordinatePairList e).map fun p => f p.1 p.2).sum =
      ∑ i : Fin e, ∑ j : Fin e, f i j := by
  rw [coordinatePairList_sum e (fun p => f p.1 p.2)]
  simpa [coordinatePairFinset] using
    (Finset.sum_product (Finset.univ : Finset (Fin e))
      (Finset.univ : Finset (Fin e))
      (fun p : Fin e × Fin e => f p.1 p.2))

theorem multiplicationCoordinateDAG_size {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (c : Fin e)
    (ps : List (Fin e × Fin e)) :
    (multiplicationCoordinateDAG D c ps).size = 1 + 6 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [multiplicationCoordinateDAG, addDAG_size, multiplicationTermDAG_size,
        ih, Nat.add_assoc]
      omega

theorem familyNodeCount_constant {σ K : Type} [CommSemiring K] (e n : ℕ)
    (family : Fin e → FiniteDAG σ K)
    (h : ∀ i, (family i).size = n) :
    familyNodeCount e family = e * n := by
  induction e with
  | zero => simp [familyNodeCount]
  | succ e ih =>
      have hprev := ih (fun i => family i.castSucc)
        (by intro i; exact h i.castSucc)
      simp only [familyNodeCount]
      rw [hprev, h (Fin.last e)]
      simp [Nat.succ_mul]

theorem multiplicationCoordinateBank_size {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) :
    (multiplicationCoordinateBank D).size = e * (1 + 6 * (e * e)) := by
  rw [multiplicationCoordinateBank, packFamily_size]
  have hfamily : ∀ c : Fin e,
      (multiplicationCoordinateFamily D c).size = 1 + 6 * (e * e) := by
    intro c
    simp [multiplicationCoordinateFamily, multiplicationCoordinateDAG_size,
      coordinatePairList_length]
  rw [familyNodeCount_constant e (1 + 6 * (e * e))
    (multiplicationCoordinateFamily D) hfamily]

theorem CoordinateSystem.coord_add {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x y : E) (i : Fin e) :
    D.coord (x + y) i = D.coord x i + D.coord y i := by
  simp [coord]

theorem inputDAG_eval {σ K : Type} [CommSemiring K] (x : σ) (ρ : σ → K) :
    (inputDAG x).eval (RingHom.id K) ρ = ρ x := by
  change OrderedProgram.run (inputDAG x).nodes (RingHom.id K) ρ (Fin.last 0) = _
  simp only [inputDAG, OrderedProgram.run, Fin.lastCases_last]

noncomputable def constantCoordinateFamily {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) :
    Fin e → FiniteDAG τ K :=
  fun i => constantDAG (D.coord x i)

noncomputable def constantCoordinateBank {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) :
    PackedFamily τ K e :=
  packFamily e (constantCoordinateFamily D x)

theorem constantCoordinateBank_size {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) :
    (constantCoordinateBank (τ := τ) D x).size = e := by
  rw [constantCoordinateBank, packFamily_size]
  rw [familyNodeCount_constant e 1 (constantCoordinateFamily D x)]
  · simp
  · intro i
    simp [constantCoordinateFamily, constantDAG]

theorem wireCoordinateBank_size {K : Type} [CommSemiring K] {e : ℕ} :
    (wireCoordinateBank (K := K) (e := e)).size = e := by
  rw [wireCoordinateBank, packFamily_size]
  rw [familyNodeCount_constant e 1 wireCoordinateFamily]
  · simp
  · intro i
    rfl

theorem addCoordinateBank_size {K : Type} [CommSemiring K] {e : ℕ} :
    (addCoordinateBank (K := K) (e := e)).size = 3 * e := by
  rw [addCoordinateBank, packFamily_size]
  rw [familyNodeCount_constant e 3 addCoordinateFamily]
  · simp [Nat.mul_comm]
  · intro i
    rfl

structure CoordinateInputData {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (τ σ : Type) where
  value : (τ → K) → σ → E
  circuits : σ → Fin e → FiniteDAG τ K
  correct : ∀ ρ x i,
    (circuits x i).eval (RingHom.id K) ρ = D.coord (value ρ x) i

def inputCoordinateBank {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} {D : CoordinateSystem K E e}
    (I : CoordinateInputData D τ σ) (x : σ) : PackedFamily τ K e :=
  packFamily e (I.circuits x)

theorem inputCoordinateBank_size {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} {D : CoordinateSystem K E e}
    (I : CoordinateInputData D τ σ) (x : σ) :
    (inputCoordinateBank I x).size = familyNodeCount e (I.circuits x) := by
  rw [inputCoordinateBank, packFamily_size]

noncomputable def translateCoordinateProgram {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e)
    (I : CoordinateInputData D τ σ) :
    {m : ℕ} → OrderedProgram σ E m → CoordinateProgram τ K e m
  | 0, .nil => ⟨0, .nil, fun i => Fin.elim0 i⟩
  | _, .snoc source instruction =>
      let previous := translateCoordinateProgram D I source
      match instruction with
      | .input s => appendCoordinateBlock previous (inputCoordinateBank I s)
      | .constant c => appendCoordinateBlock previous (constantCoordinateBank D c)
      | .wire a =>
          substituteCoordinateBlock previous wireCoordinateBank
            (fun q => match q with
              | .inl i => previous.output a i
              | .inr i => previous.output a i)
      | .add a b =>
          substituteCoordinateBlock previous addCoordinateBank
            (fun q => match q with
              | .inl i => previous.output a i
              | .inr i => previous.output b i)
      | .mul a b =>
          substituteCoordinateBlock previous (multiplicationCoordinateBank D)
            (fun q => match q with
              | .inl i => previous.output a i
              | .inr i => previous.output b i)

end P06SubfieldNormCircuit

namespace P06SubfieldNormCircuit

open P06TwoTreeCircuit

variable {K E τ σ : Type} [Field K] [Field E] [Algebra K E] {e m : ℕ}
    (D : CoordinateSystem K E e) (I : CoordinateInputData D τ σ)

/-- Input banks are charged once per source input node, independently of fan-out. -/
def coordinateInputCost {D : CoordinateSystem K E e} (I : CoordinateInputData D τ σ) :
    {n : ℕ} → OrderedProgram σ E n → ℕ
  | _, .nil => 0
  | _, .snoc p op => coordinateInputCost I p + match op with
    | .input x => familyNodeCount e (I.circuits x)
    | _ => 0

theorem translateCoordinateProgram_size_le (source : OrderedProgram σ E m) :
    (translateCoordinateProgram D I source).size ≤
      coordinateInputCost I source + m * (e * (3 + 6 * (e * e))) := by
  induction source with
  | nil => simp [translateCoordinateProgram, coordinateInputCost]
  | @snoc n p op ih =>
    have h : 3 * e ≤ e * (3 + 6 * (e * e)) := by
      rw [Nat.mul_comm 3 e]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hm : e * (1 + 6 * (e * e)) ≤ e * (3 + 6 * (e * e)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (by decide) _)
    cases op <;> simp only [translateCoordinateProgram, coordinateInputCost,
      appendCoordinateBlock, substituteCoordinateBlock, inputCoordinateBank_size,
      constantCoordinateBank_size, wireCoordinateBank_size, addCoordinateBank_size,
      multiplicationCoordinateBank_size, Nat.succ_mul n] <;> omega

open MvPolynomial

section ScalarInputs

variable (one : Fin e) (hone : D.basis one = 1)
include hone

theorem coord_algebraMap (x : K) (i : Fin e) :
    D.coord (algebraMap K E x) i = if i = one then x else 0 := by
  rw [← (Algebra.smul_def x (1 : E)).trans (mul_one _)]
  rw [← hone]
  simp [CoordinateSystem.coord, Finsupp.single_apply, eq_comm]

/-- A base-field variable needs one input node and one zero per other coordinate. -/
noncomputable def scalarCoordinateInputs (σ : Type) : CoordinateInputData D σ σ where
  value ρ x := algebraMap K E (ρ x)
  circuits x i := if i = one then inputDAG x else constantDAG 0
  correct ρ x i := by
    rw [coord_algebraMap D one hone]
    split <;> simp [inputDAG_eval, constantDAG_eval]

theorem scalarCoordinateInputs_size (source : OrderedProgram σ E m) :
    (translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source).size ≤
      m * e + m * (e * (3 + 6 * (e * e))) := by
  apply (translateCoordinateProgram_size_le D _ source).trans
  apply Nat.add_le_add_right
  have count (x : σ) :
      familyNodeCount e ((scalarCoordinateInputs D one hone σ).circuits x) = e := by
    rw [familyNodeCount_constant e 1]
    · exact Nat.mul_one e
    · intro i
      simp only [scalarCoordinateInputs]
      split <;> rfl
  induction source with
  | nil => simp [coordinateInputCost]
  | @snoc n p op ih =>
    cases op <;> simp only [coordinateInputCost, count, Nat.succ_mul n] <;> omega

end ScalarInputs

private theorem mulBankPoly (i : Fin e) (ρ : Fin e ⊕ Fin e → MvPolynomial σ K) :
    (multiplicationCoordinateBank D).nodes.run C ρ ((multiplicationCoordinateBank D).output i) =
      ∑ a : Fin e, ∑ b : Fin e,
        ρ (.inl a) * ρ (.inr b) * C (D.multiplication a b i) := by
  let f (a b : Fin e) := ρ (.inl a) * ρ (.inr b) * C (D.multiplication a b i)
  have term (a b : Fin e) :
      (multiplicationTermDAG a b (D.multiplication a b i)).eval C ρ = f a b := by
    simp only [FiniteDAG.eval, FiniteDAG.evalAt, multiplicationTermDAG, OrderedProgram.run,
      Fin.lastCases_last, Fin.lastCases_castSucc, f]
  rw [multiplicationCoordinateBank, packFamily_eval, multiplicationCoordinateFamily,
    ← coordinatePairList_sum_eq_nested e f]
  generalize coordinatePairList e = ps
  induction ps with
  | nil =>
    simp only [multiplicationCoordinateDAG, constantDAG, FiniteDAG.eval, FiniteDAG.evalAt,
      OrderedProgram.run, Fin.lastCases_last, map_zero, List.map_nil, List.sum_nil]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [multiplicationCoordinateDAG, addDAG_eval, term, ih, List.map_cons, List.sum_cons]

private theorem coeff_mulBank (i : Fin e) (ρ : Fin e ⊕ Fin e → MvPolynomial σ K)
    (x y : MvPolynomial σ E)
    (hx : ∀ a d, coeff d (ρ (.inl a)) = D.coord (coeff d x) a)
    (hy : ∀ b d, coeff d (ρ (.inr b)) = D.coord (coeff d y) b)
    (d : σ →₀ ℕ) :
    coeff d ((multiplicationCoordinateBank D).nodes.run C ρ
      ((multiplicationCoordinateBank D).output i)) = D.coord (coeff d (x * y)) i := by
  classical
  have scale (p : MvPolynomial σ K) (c : K) : coeff d (p * C c) = coeff d p * c := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  have coordSum (s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (f : _ → E) :
      D.coord (∑ z ∈ s, f z) i = ∑ z ∈ s, D.coord (f z) i :=
    map_sum (D.basis.coord i) f s
  rw [mulBankPoly, coeff_mul x y, coordSum]
  simp only [coeff_sum, scale, coeff_mul, hx, hy, Finset.sum_mul, D.coord_mul]
  rw [Finset.sum_comm (s := Finset.antidiagonal d)]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

private noncomputable def polyBankValue (b : CoordinateProgram σ K e m) (j : Fin m) (i : Fin e) :
    MvPolynomial σ K := b.program.run C X (b.output j i)

section Polynomial

variable (one : Fin e) (hone : D.basis one = 1)

/-- Ordinary coefficients at every monomial and every node, without polynomial
    interpolation or any field-cardinality constraint. -/
theorem translateCoordinateProgram_coeff (source : OrderedProgram σ E m)
    (j : Fin m) (i : Fin e) (d : σ →₀ ℕ) :
    let b := translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source
    coeff d (b.program.run C X (b.output j i)) =
      D.coord (coeff d (source.run C X j)) i := by
  classical
  let I := scalarCoordinateInputs D one hone σ
  change coeff d (polyBankValue (translateCoordinateProgram D I source) j i) = _
  induction source generalizing i d with
  | nil => exact Fin.elim0 j
  | @snoc n p op ih =>
    induction j using Fin.lastCases with
    | cast j =>
      cases op <;> simp only [translateCoordinateProgram] <;>
        simp only [polyBankValue, appendCoordinateBlock, substituteCoordinateBlock,
          Fin.lastCases_castSucc, OrderedProgram.run_append_prefix,
          OrderedProgram.run_substitute_prefix, OrderedProgram.run] <;> exact ih j i d
    | last =>
      cases op <;> simp only [translateCoordinateProgram] <;>
        simp only [polyBankValue, appendCoordinateBlock, substituteCoordinateBlock,
          Fin.lastCases_last, OrderedProgram.run_append, OrderedProgram.run_substitute,
          OrderedProgram.run]
      · rename_i x
        rw [inputCoordinateBank, packFamily_eval]
        have hX : coeff d (X x : MvPolynomial σ E) =
            algebraMap K E (coeff d (X x : MvPolynomial σ K)) := by
          simp [coeff_X, apply_ite (algebraMap K E)]
        rw [hX, coord_algebraMap D one hone]
        simp only [I, scalarCoordinateInputs]
        split <;> simp only [inputDAG, constantDAG, FiniteDAG.eval, FiniteDAG.evalAt,
          OrderedProgram.run, Fin.lastCases_last, map_zero, coeff_zero]
      · rw [wireCoordinateBank, packFamily_eval, wireCoordinateFamily]
        simp only [inputDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
          Fin.lastCases_last]
        exact ih _ i d
      · rw [constantCoordinateBank, packFamily_eval, constantCoordinateFamily]
        simp only [constantDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
          Fin.lastCases_last, coeff_C]
        split <;> simp [CoordinateSystem.coord]
      · rename_i a b
        rw [addCoordinateBank, packFamily_eval, addCoordinateFamily]
        simp only [addCoordinateDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
          Fin.lastCases_last, Fin.lastCases_castSucc, coeff_add, D.coord_add]
        exact congrArg₂ (· + ·) (ih a i d) (ih b i d)
      · rename_i a b
        apply coeff_mulBank
        · exact fun c z => ih a c z
        · exact fun c z => ih b c z

/-- Coefficient membership suffices; no independently supplied K polynomial or circuit. -/
theorem translateCoordinateProgram_descent (source : OrderedProgram σ E m) (j : Fin m)
    (h : ∀ d, ∃ x : K, coeff d (source.run C X j) = algebraMap K E x) :
    let b := translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source
    MvPolynomial.map (algebraMap K E) (b.program.run C X (b.output j one)) =
      source.run C X j := by
  apply MvPolynomial.ext
  intro d
  obtain ⟨x, hx⟩ := h d
  have hc := translateCoordinateProgram_coeff D one hone source j one d
  rw [hx, coord_algebraMap D one hone, if_pos rfl] at hc
  rw [coeff_map, hc, hx]

end Polynomial

end P06SubfieldNormCircuit

namespace P06SubfieldNormCircuit

open P06TwoTreeCircuit Module MvPolynomial

variable {K E σ : Type} [Field K] [Field E] [Algebra K E] {e m t r : ℕ}

theorem literal_roundtrip {A B : Type} (f : A ≃ B) (p : OrderedProgram σ A m) :
    mapLiterals f.symm (mapLiterals f p) = p := by
  induction p with
  | nil => rfl
  | snoc p op ih => cases op <;> simp [mapLiterals, ih]

theorem literalCount_le {A : Type} (p : OrderedProgram σ A m) : literalCount p ≤ m := by
  induction p with
  | nil => exact Nat.le_refl _
  | snoc p op ih => cases op <;> simp only [literalCount] <;> omega

variable [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
    (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin t) (ZMod 2) E)
    (D : CoordinateSystem K E e)

theorem conversionDAG_size (table : Fin t → BinaryWord r) (w : BinaryWord t)
    (js : List (Fin t)) : (conversionDAG A table w js).size = 1 + 2 * js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [conversionDAG, addDAG_size, constantDAG, ih, List.length_cons]
    omega

theorem literalCoordinate_eval (w : BinaryWord t) (i : Fin e) :
    (literalCoordinate A B D w i).eval (RingHom.id K) Empty.elim =
      D.coord (B.equivFun.symm w) i := by
  let f (j : Fin t) := D.coord (w j • B j) i
  have term (j : Fin t) :
      (if w j = 0 then (0 : K) else A.equivFun.symm (conversionMatrix A B D i j)) = f j := by
    have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases bits (w j) with h | h <;> simp [h, f, conversionMatrix, CoordinateSystem.coord]
  have aux (js : List (Fin t)) :
      (conversionDAG A (conversionMatrix A B D i) w js).eval (RingHom.id K) Empty.elim =
        (js.map f).sum := by
    induction js with
    | nil => exact constantDAG_eval 0 _
    | cons j js ih =>
      rw [conversionDAG, addDAG_eval, constantDAG_eval, term, ih, List.map_cons, List.sum_cons]
  rw [literalCoordinate, aux, list_map_sum_toList, Basis.equivFun_symm_apply]
  exact (map_sum (D.basis.coord i) (fun j => w j • B j) Finset.univ).symm

theorem literalWork_eq (p : OrderedProgram σ (BinaryWord t) m) :
    literalWork A B D p = literalCount p * (e * (1 + 2 * t)) := by
  have size (w : BinaryWord t) :
      familyNodeCount e (literalCoordinate A B D w) = e * (1 + 2 * t) := by
    apply familyNodeCount_constant
    intro i
    simp [literalCoordinate, conversionDAG_size]
  induction p with
  | nil => simp [literalWork, literalCount]
  | snoc p op ih => cases op <;> simp [literalWork, literalCount, size, ih, Nat.add_mul]

omit [Algebra (ZMod 2) E] in
theorem storedSystem_eq : storedSystem A D = D := by
  cases D
  simp [storedSystem, productTable]

theorem compileWords_eq (one : Fin e) (hone : D.basis one = 1)
    (p : OrderedProgram σ (BinaryWord t) m) :
    compileWords A B D one p =
      translateCoordinateProgram D (scalarCoordinateInputs D one hone σ)
        (mapLiterals B.equivFun.symm p) := by
  induction p with
  | nil => rfl
  | snoc p op ih =>
    cases op <;> simp only [compileWords, mapLiterals, translateCoordinateProgram,
      storedSystem_eq, literalCoordinate_eval] <;> rw [ih] <;> try rfl
    all_goals
      congr 1
      funext q
      cases q <;> rfl

theorem literalCount_map {U V : Type} (f : U → V) (p : OrderedProgram σ U m) :
    literalCount (mapLiterals f p) = literalCount p := by
  induction p with
  | nil => rfl
  | snoc p op ih => cases op <;> simp [mapLiterals, literalCount, ih]

/-- From an actual E program, encode its literals in B, compile and re-encode
    the target in A. The first bound counts conversion DAGs and target gates.
    The second counts literal payloads of source and target plus the two fixed
    tables. It does not count tags, addresses, or table-construction time. -/
theorem finite_coordinate_descent [Finite E] (p : OrderedProgram σ E m) (j : Fin m)
    (h : ∀ d, ∃ x : K, coeff d (p.run C X j) = algebraMap K E x) :
    let e := finrank K E
    let one : Fin e := ⟨0, Module.finrank_pos⟩
    let D := (normalizedSystem K E).val
    let src := mapLiterals B.equivFun p
    let target := compileWords A B D one src
    let encoded := mapLiterals A.equivFun target.program
    let budget := m * e + m * (e * (3 + 6 * (e * e)))
    MvPolynomial.map (algebraMap K E)
      ((mapLiterals A.equivFun.symm encoded).run C X (target.output j one)) = p.run C X j ∧
    literalWork A B D src + target.size ≤ literalCount p * (e * (1 + 2 * t)) + budget ∧
    literalCount src * t + (e * t + e * e * e + literalCount encoded) * r ≤
      literalCount p * t + (e * t + e * e * e + budget) * r := by
  let D := (normalizedSystem K E).val
  let one : Fin (finrank K E) := ⟨0, Module.finrank_pos⟩
  have hone : D.basis one = 1 := (normalizedSystem K E).property
  let src := mapLiterals B.equivFun p
  have correct : compileWords A B D one src =
      translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) p := by
    rw [compileWords_eq A B D one hone, show mapLiterals B.equivFun.symm src = p from
      literal_roundtrip B.equivFun.toEquiv p]
  dsimp only
  have bound := scalarCoordinateInputs_size D one hone p
  have round (n : ℕ) (q : OrderedProgram σ K n) :
      mapLiterals A.equivFun.symm (mapLiterals A.equivFun q) = q :=
    literal_roundtrip A.equivFun.toEquiv q
  rw [round, correct, literalWork_eq, literalCount_map]
  refine ⟨translateCoordinateProgram_descent D one hone p j h, Nat.add_le_add_left bound _, ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  exact (literalCount_le _).trans bound

end P06SubfieldNormCircuit

namespace P06SubsetSweep

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- One zeta-transform update, reading both entries from the previous layer. -/
def toggle (a : α) (f : Finset α → R) (s : Finset α) : R :=
  if a ∈ s then f s + f (s.erase a) else f s

theorem toggle_involutive (hchar : ∀ x : R, x + x = 0)
    (a : α) (f : Finset α → R) : toggle a (toggle a f) = f := by
  funext s
  by_cases h : a ∈ s
  · simp only [toggle, h, ↓reduceIte, Finset.notMem_erase]
    calc
      (f s + f (s.erase a)) + f (s.erase a) =
          f s + (f (s.erase a) + f (s.erase a)) := by ac_rfl
      _ = f s := by rw [hchar]; simp
  · simp [toggle, h]

/-- A sweep shares each layer; its inverse applies coordinates in reverse. -/
def sweep (coordinates : List α) (f : Finset α → R) : Finset α → R :=
  coordinates.foldl (fun state a => toggle a state) f

@[simp] theorem sweep_nil (f : Finset α → R) : sweep [] f = f := rfl
@[simp] theorem sweep_cons (a : α) (as : List α) (f : Finset α → R) :
    sweep (a :: as) f = sweep as (toggle a f) := rfl
@[simp] theorem sweep_append (as bs : List α) (f : Finset α → R) :
    sweep (as ++ bs) f = sweep bs (sweep as f) := by
  simp [sweep, List.foldl_append]

/-- In characteristic two the backwards sweep exactly undoes the forwards sweep,
without a no-duplicates hypothesis. -/
theorem sweep_reverse_inverse (hchar : ∀ x : R, x + x = 0)
    (as : List α) (f : Finset α → R) : sweep as.reverse (sweep as f) = f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
      rw [sweep_cons, List.reverse_cons, sweep_append, ih]
      simp [sweep, toggle_involutive hchar]

open scoped BigOperators

/-- Direct subset-zeta transform, indexed by the coordinates already swept. -/
def directZeta (coordinates : Finset α) (f : Finset α → R) (s : Finset α) : R :=
  ∑ t ∈ (coordinates ∩ s).powerset, f (s \ t)

/-- Split a powerset sum into subsets excluding and including a fresh coordinate. -/
theorem sum_powerset_insert (a : α) (u : Finset α) (ha : a ∉ u)
    (g : Finset α → R) :
    (∑ t ∈ (insert a u).powerset, g t) =
      (∑ t ∈ u.powerset, g t) + ∑ t ∈ u.powerset, g (insert a t) := by
  have hdis : Disjoint u.powerset (u.powerset.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht'
    exact ha ((Finset.mem_powerset.mp ht) (by simp))
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image]
  intro x hx y hy hxy
  have hax : a ∉ x := fun h => ha ((Finset.mem_powerset.mp hx) h)
  have hay : a ∉ y := fun h => ha ((Finset.mem_powerset.mp hy) h)
  have h := congrArg (fun z : Finset α => z.erase a) hxy
  simpa [hax, hay] using h

/-- Sweeping a fresh coordinate adds exactly the subsets containing it. -/
theorem directZeta_insert (a : α) (u : Finset α) (ha : a ∉ u)
    (f : Finset α → R) :
    directZeta (insert a u) f = toggle a (directZeta u f) := by
  funext s
  by_cases hs : a ∈ s
  · have hinter : insert a u ∩ s = insert a (u ∩ s) := by
      ext x
      simp [hs, and_or_left]
    have hnot : a ∉ u ∩ s := by simp [ha]
    have herase : u ∩ s.erase a = u ∩ s := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨h.1, h.2.2⟩
      · intro h
        exact ⟨h.1, ⟨fun hx => ha (hx ▸ h.1), h.2⟩⟩
    rw [directZeta, hinter, sum_powerset_insert a _ hnot]
    simp only [toggle, hs, ↓reduceIte, directZeta, herase]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sdiff_insert, Finset.erase_sdiff_comm]
  · have hinter : insert a u ∩ s = u ∩ s := by
      ext x
      simp [hs, and_or_left]
    simp [directZeta, toggle, hs, hinter]

/-- A no-duplicate sweep computes the direct subset-zeta transform. -/
theorem sweep_eq_directZeta (coordinates : List α)
    (hn : coordinates.Nodup) (f : Finset α → R) :
    sweep coordinates f = directZeta coordinates.toFinset f := by
  induction coordinates using List.reverseRecOn with
  | nil =>
      funext s
      simp [sweep, directZeta]
  | append_singleton as a ih =>
      have hnrev : (a :: as.reverse).Nodup := by
        have h : (as ++ [a]).reverse.Nodup := List.nodup_reverse.mpr hn
        simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using h
      have hna : a ∉ as := by simpa using (List.nodup_cons.mp hnrev).1
      have hnas : as.Nodup := List.nodup_reverse.mp (List.nodup_cons.mp hnrev).2
      rw [sweep_append, sweep_cons, sweep_nil, ih hnas]
      have hl : (as ++ [a]).toFinset = insert a as.toFinset := by
        ext z
        simp
      rw [hl]
      exact (directZeta_insert a as.toFinset (by simpa using hna) f).symm

/-- Sweeping every coordinate is the usual sum over all subsets. -/
theorem directZeta_univ {β : Type*} [DecidableEq β] [Fintype β]
    (f : Finset β → R) (s : Finset β) :
    directZeta Finset.univ f s = ∑ t ∈ s.powerset, f t := by
  have complement_invol (t : Finset β) (ht : t ⊆ s) : s \ (s \ t) = t := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hs, hnot⟩
      by_contra hnt
      exact hnot ⟨hs, hnt⟩
    · intro ht'
      exact ⟨ht ht', by simp [ht']⟩
  simp only [directZeta, Finset.univ_inter]
  apply Finset.sum_bij (fun t _ => s \ t)
  · intro t ht
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro x hx y hy hxy
    have h := congrArg (fun z : Finset β => s \ z) hxy
    simpa [complement_invol x (Finset.mem_powerset.mp hx),
      complement_invol y (Finset.mem_powerset.mp hy)] using h
  · intro t ht
    refine ⟨s \ t, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
    exact complement_invol t (Finset.mem_powerset.mp ht)
  · intro t ht
    rfl

/-- Over characteristic two, the full zeta transform is its own inverse. -/
theorem directZeta_univ_involutive (n : ℕ)
    (hchar : ∀ x : R, x + x = 0) (f : Finset (Fin n) → R) :
    directZeta Finset.univ (directZeta Finset.univ f) = f := by
  let coordinates := List.finRange n
  have hn : coordinates.Nodup := List.nodup_finRange n
  have hu : coordinates.toFinset = Finset.univ := by
    ext i
    simp [coordinates]
  have hrev : coordinates.reverse.toFinset = Finset.univ := by
    simpa using hu
  have hforward := sweep_eq_directZeta coordinates hn f
  have hback := sweep_eq_directZeta coordinates.reverse
    (List.nodup_reverse.mpr hn) (directZeta Finset.univ f)
  rw [hu] at hforward
  rw [hrev] at hback
  rw [← hback, ← hforward]
  exact sweep_reverse_inverse hchar coordinates f

end P06SubsetSweep

namespace P06TableCircuit

open P06TwoTreeCircuit

namespace Instruction

def weaken {σ C : Type} {n : ℕ} (extra : ℕ) :
    P06TwoTreeCircuit.Instruction σ C n → P06TwoTreeCircuit.Instruction σ C (n + extra)
  | .input i => .input i
  | .wire i => .wire (Fin.castAdd extra i)
  | .constant c => .constant c
  | .add i j => .add (Fin.castAdd extra i) (Fin.castAdd extra j)
  | .mul i j => .mul (Fin.castAdd extra i) (Fin.castAdd extra j)

end Instruction

def layerLoop {σ C : Type} {base count : ℕ}
    (p : OrderedProgram σ C base)
    (ops : Fin count → P06TwoTreeCircuit.Instruction σ C base) :
    (j : ℕ) → j ≤ count → OrderedProgram σ C (base + j)
  | 0, _ => by simpa using p
  | j + 1, hj =>
      .snoc (layerLoop p ops j (by omega)) (Instruction.weaken j (ops ⟨j, by omega⟩))

def instructionValue {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {base : ℕ} (p : OrderedProgram σ C base) (coeff : C →+* R) (ρ : σ → R) :
    P06TwoTreeCircuit.Instruction σ C base → R
  | .input i => ρ i
  | .wire i => p.run coeff ρ i
  | .constant c => coeff c
  | .add i j => p.run coeff ρ i + p.run coeff ρ j
  | .mul i j => p.run coeff ρ i * p.run coeff ρ j

theorem run_layerLoop_prefix {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {base count : ℕ} (p : OrderedProgram σ C base)
    (ops : Fin count → P06TwoTreeCircuit.Instruction σ C base)
    (coeff : C →+* R) (ρ : σ → R) (j : ℕ) (hj : j ≤ count) (i : Fin base) :
    (layerLoop p ops j hj).run coeff ρ (Fin.castAdd j i) = p.run coeff ρ i := by
  induction j with
  | zero => simp [layerLoop]
  | succ j ih =>
      have heq : Fin.castAdd (j + 1) i = (Fin.castAdd j i).castSucc := by
        apply Fin.ext
        rfl
      rw [heq]
      simpa [layerLoop, OrderedProgram.run, Fin.lastCases_castSucc] using
        ih (by omega)

theorem run_layerLoop_output {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {base count : ℕ} (p : OrderedProgram σ C base)
    (ops : Fin count → P06TwoTreeCircuit.Instruction σ C base)
    (coeff : C →+* R) (ρ : σ → R) (j : ℕ) (hj : j ≤ count) (i : Fin j) :
    (layerLoop p ops j hj).run coeff ρ (Fin.natAdd base i) =
      instructionValue p coeff ρ (ops ⟨i.val, by omega⟩) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
      refine Fin.lastCases ?_ ?_ i
      · cases h : ops ⟨j, by omega⟩ <;>
          simp [layerLoop, Instruction.weaken, instructionValue, OrderedProgram.run,
            Fin.natAdd_last, Fin.lastCases_last, run_layerLoop_prefix, h]
      · intro q
        rw [Fin.natAdd_castSucc, layerLoop]
        simp only [OrderedProgram.run, Fin.lastCases_castSucc]
        exact ih (by omega) q

/-- Every layer output is a distinct newly appended wire. -/
theorem layer_output {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {base count : ℕ} (p : OrderedProgram σ C base)
    (ops : Fin count → P06TwoTreeCircuit.Instruction σ C base)
    (coeff : C →+* R) (ρ : σ → R) (i : Fin count) :
    (layerLoop p ops count le_rfl).run coeff ρ (Fin.natAdd base i) =
      instructionValue p coeff ρ (ops i) := by
  simpa using run_layerLoop_output p ops coeff ρ count le_rfl i

/-- A single shared DAG with one output wire per table key. -/
structure Table (σ C ι : Type) where
  size : ℕ
  program : OrderedProgram σ C size
  output : ι → Fin size

def Table.value {σ C R ι : Type} [CommSemiring C] [CommSemiring R]
    (table : Table σ C ι) (coeff : C →+* R) (ρ : σ → R) (i : ι) : R :=
  table.program.run coeff ρ (table.output i)

/-- Load each key from an input or constant instruction into one explicit node. -/
def initialTableFrom {σ ι C : Type} {count : ℕ} (index : ι ≃ Fin count)
    (source : ι → P06TwoTreeCircuit.Instruction σ C 0) : Table σ C ι :=
  { size := 0 + count
    program := layerLoop OrderedProgram.nil (fun i => source (index.symm i)) count le_rfl
    output := fun i => Fin.natAdd 0 (index i) }

theorem initialTableFrom_value {σ ι C R : Type} [CommSemiring C] [CommSemiring R]
    {count : ℕ} (index : ι ≃ Fin count)
    (source : ι → P06TwoTreeCircuit.Instruction σ C 0)
    (coeff : C →+* R) (ρ : σ → R) (i : ι) :
    (initialTableFrom index source).value coeff ρ i =
      instructionValue OrderedProgram.nil coeff ρ (source i) := by
  change (layerLoop OrderedProgram.nil (fun i => source (index.symm i))
    count le_rfl).run coeff ρ (Fin.natAdd 0 (index i)) = _
  rw [layer_output]
  simp

/-- Load each table key as one explicit input node. -/
def initialTable {ι C : Type} {count : ℕ} (index : ι ≃ Fin count) : Table ι C ι :=
  { size := 0 + count
    program := layerLoop OrderedProgram.nil (fun i => .input (index.symm i)) count le_rfl
    output := fun i => Fin.natAdd 0 (index i) }

theorem initialize_value {ι C R : Type} [CommSemiring C] [CommSemiring R]
    {count : ℕ} (index : ι ≃ Fin count) (coeff : C →+* R) (ρ : ι → R) (i : ι) :
    (initialTable (C := C) index).value coeff ρ i = ρ i := by
  change (layerLoop OrderedProgram.nil (fun i => .input (index.symm i))
    count le_rfl).run coeff ρ (Fin.natAdd 0 (index i)) = _
  rw [layer_output]
  simp [instructionValue]

/-- One simultaneous sparse-update layer; each output gets one new node. -/
def updateLayer {σ C ι : Type} {count : ℕ} (index : ι ≃ Fin count)
    (table : Table σ C ι) (active : ι → Bool) (previous : ι → ι) :
    Table σ C ι :=
  let ops : Fin count → P06TwoTreeCircuit.Instruction σ C table.size := fun j =>
    let i := index.symm j
    if active i then .add (table.output i) (table.output (previous i))
    else .wire (table.output i)
  { size := table.size + count
    program := layerLoop table.program ops count le_rfl
    output := fun i => Fin.natAdd table.size (index i) }

theorem updateLayer_value {σ C R ι : Type} [CommSemiring C] [CommSemiring R]
    {count : ℕ} (index : ι ≃ Fin count) (table : Table σ C ι)
    (active : ι → Bool) (previous : ι → ι) (coeff : C →+* R) (ρ : σ → R) (i : ι) :
    (updateLayer index table active previous).value coeff ρ i =
      if active i then table.value coeff ρ i + table.value coeff ρ (previous i)
      else table.value coeff ρ i := by
  change (layerLoop table.program _ count le_rfl).run coeff ρ
    (Fin.natAdd table.size (index i)) = _
  rw [layer_output]
  simp only [Equiv.symm_apply_apply]
  split_ifs <;> rfl

/-- Sweeping all requested coordinates keeps every rank/subset entry shared. -/
def rankedSweep {σ C α K : Type} [DecidableEq α] {count : ℕ}
    (index : (K × Finset α) ≃ Fin count) :
    Table σ C (K × Finset α) → List α → Table σ C (K × Finset α)
  | table, [] => table
  | table, a :: rest =>
      rankedSweep index
        (updateLayer index table (fun p => decide (a ∈ p.2))
          (fun p => (p.1, p.2.erase a))) rest

theorem rankedSweep_value {σ C R α K : Type} [DecidableEq α]
    [CommSemiring C] [CommRing R] {count : ℕ}
    (index : (K × Finset α) ≃ Fin count) (table : Table σ C (K × Finset α))
    (coords : List α) (coeff : C →+* R) (ρ : σ → R) (rank : K) (s : Finset α) :
    (rankedSweep index table coords).value coeff ρ (rank, s) =
      P06SubsetSweep.sweep coords (fun t => table.value coeff ρ (rank, t)) s := by
  induction coords generalizing table with
  | nil => rfl
  | cons a rest ih =>
      rw [rankedSweep, P06SubsetSweep.sweep_cons, ih]
      congr 1
      funext t
      simpa [P06SubsetSweep.toggle] using
        updateLayer_value index table (fun p => decide (a ∈ p.2))
          (fun p => (p.1, p.2.erase a)) coeff ρ (rank, t)

theorem rankedSweep_size {σ C α K : Type} [DecidableEq α] {count : ℕ}
    (index : (K × Finset α) ≃ Fin count) (table : Table σ C (K × Finset α))
    (coords : List α) :
    (rankedSweep index table coords).size = table.size + coords.length * count := by
  induction coords generalizing table with
  | nil => simp [rankedSweep]
  | cons a rest ih =>
      rw [rankedSweep, ih]
      simp [updateLayer, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end P06TableCircuit

namespace P06SubfieldNorm

theorem coeff_coefficientMap {R : Type*} {ι : Type*} [CommSemiring R]
    [DecidableEq ι] (σ : R ≃+* R) (p : MvPolynomial ι R) (e : ι →₀ ℕ) :
    MvPolynomial.coeff e (coefficientMap σ p) = σ (MvPolynomial.coeff e p) := by
  rw [coefficientMap, MvPolynomial.coeff_map]
  rfl

theorem coefficientMap_eq_self_iff {R : Type*} {ι : Type*} [CommSemiring R]
    [DecidableEq ι] (σ : R ≃+* R) (p : MvPolynomial ι R) :
    coefficientMap σ p = p ↔
      ∀ e : ι →₀ ℕ, σ (MvPolynomial.coeff e p) = MvPolynomial.coeff e p := by
  constructor
  · intro h e
    rw [← coeff_coefficientMap σ p e, h]
  · intro h
    ext e
    rw [coeff_coefficientMap]
    exact h e

noncomputable def coefficientOrbitNorm {R : Type*} {ι : Type*}
    [CommSemiring R] [DecidableEq ι] (σ : R ≃+* R)
    (P : MvPolynomial ι R) (t : ℕ) : MvPolynomial ι R :=
  ∏ i ∈ Finset.range t, coefficientMap (σ ^ i) P

/-- The characteristic-two geometric repair factor. -/
def geometricSeries {R : Type*} [Semiring R] (t : R) (e : ℕ) : R :=
  ∑ i ∈ Finset.range e, t ^ i

theorem one_sub_mul_geometricSeries {R : Type*} [CommRing R] (t : R) (e : ℕ) :
    ((1 : R) - t) * geometricSeries t e = (1 : R) - t ^ e := by
  induction e with
  | zero => simp [geometricSeries]
  | succ e ih =>
      simp only [geometricSeries, Finset.sum_range_succ]
      simp only [geometricSeries] at ih
      calc
        ((1 : R) - t) * ((∑ i ∈ Finset.range e, t ^ i) + t ^ e) =
            ((1 : R) - t) * (∑ i ∈ Finset.range e, t ^ i) + ((1 : R) - t) * t ^ e := by ring
        _ = ((1 : R) - t ^ e) + ((1 : R) - t) * t ^ e := by rw [ih]
        _ = (1 : R) - t ^ (e + 1) := by rw [pow_succ]; ring

theorem one_add_mul_geometricSeries {R : Type*} [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (t : R) (e : ℕ) :
    ((1 : R) + t) * geometricSeries t e = (1 : R) + t ^ e := by
  have hsub := one_sub_mul_geometricSeries t e
  have hneg (x : R) : -x = x := by
    have hx := hchar x
    calc
      -x = -(x + x) + x := by abel
      _ = x := by rw [hx]; simp
  calc
    ((1 : R) + t) * geometricSeries t e = ((1 : R) - t) * geometricSeries t e := by
      congr 1
      rw [sub_eq_add_neg, hneg t]
    _ = (1 : R) - t ^ e := hsub
    _ = (1 : R) + t ^ e := by rw [sub_eq_add_neg, hneg (t ^ e)]

theorem map_geometricSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (t : R) (e : ℕ) :
    f (geometricSeries t e) = geometricSeries (f t) e := by
  simp [geometricSeries, map_sum, map_pow]

theorem repair_times_geometricSeries {A B : Type*} [CommRing A] [CommRing B]
    (hchar : ∀ x : B, x + x = 0) (zeroEval boolEval : A →+* B)
    (P n : A) (N : B) (e : ℕ)
    (hPzero : zeroEval P = 0) (hPbool : boolEval P = 1 + N)
    (hnbool : boolEval n = N) :
    zeroEval (P * geometricSeries n e) = 0 ∧
      boolEval (P * geometricSeries n e) = 1 + N ^ e := by
  constructor
  · rw [map_mul, hPzero, map_geometricSeries]
    simp [geometricSeries]
  · rw [map_mul, hPbool, map_geometricSeries, hnbool]
    exact one_add_mul_geometricSeries hchar N e

@[simp] theorem zeroSlotEval_liftTargetPoly {n : ℕ} (N : TargetPoly n) :
    zeroSlotEval n (liftTargetPoly N) = N := by
  simp [zeroSlotEval, liftTargetPoly, sourceZeroMap, MvPolynomial.bind₁_rename]
@[simp] theorem generatorSlotEval_liftTargetPoly {n : ℕ} (N : TargetPoly n) :
    generatorSlotEval n (liftTargetPoly N) = N := by
  simp [generatorSlotEval, liftTargetPoly, sourceGeneratorMap, MvPolynomial.bind₁_rename]

noncomputable def coordinateFactorProduct {n : ℕ} (e : Fin n →₀ ℕ) :
    List (Fin n) → TargetPoly n
  | [] => 1
  | i :: is => (MvPolynomial.X i : TargetPoly n) ^ e i *
      coordinateFactorProduct e is

@[simp] theorem zeroSlotEval_slot {n : ℕ} (i : Fin n) :
    zeroSlotEval n (MvPolynomial.X (Sum.inr i)) = 0 := by
  simp [zeroSlotEval, sourceZeroMap]

@[simp] theorem generatorSlotEval_slot {n : ℕ} (i : Fin n) :
    generatorSlotEval n (MvPolynomial.X (Sum.inr i)) =
      (MvPolynomial.X i : TargetPoly n) ^ 2 + MvPolynomial.X i := by
  simp [generatorSlotEval, sourceGeneratorMap]

theorem monomialSourceRepair_zero {n : ℕ} (e : Fin n →₀ ℕ)
    (is : List (Fin n)) :
    zeroSlotEval n (monomialSourceRepair e is) = 0 := by
  induction is with
  | nil => simp [monomialSourceRepair]
  | cons i is ih =>
      rw [monomialSourceRepair, map_add, map_mul, map_mul,
        zeroSlotEval_slot, zeroSlotEval_liftTargetPoly, ih]
      simp
theorem monomialSourceRepair_generator {n : ℕ} (e : Fin n →₀ ℕ)
    (is : List (Fin n)) :
    generatorSlotEval n (monomialSourceRepair e is) =
      coordinateFactorProduct e is + coordinateReductionProduct e is := by
  induction is with
  | nil =>
      simp [monomialSourceRepair, coordinateFactorProduct,
        coordinateReductionProduct, target_add_self_eq_zero]
  | cons i is ih =>
      have hid := (monomialCoordinateData e i).identity
      rw [monomialSourceRepair, map_add, map_mul, map_mul,
        generatorSlotEval_slot, generatorSlotEval_liftTargetPoly,
        generatorSlotEval_liftTargetPoly, ih]
      have hmul :
          (monomialCoordinateData e i).generator *
              ((monomialCoordinateData e i).quotient *
                coordinateReductionProduct e is) =
            ((monomialCoordinateData e i).factor +
              (monomialCoordinateData e i).reduction) *
                coordinateReductionProduct e is := by
        rw [← mul_assoc, ← hid]
      rw [show
        ((MvPolynomial.X i : TargetPoly n) ^ 2 + MvPolynomial.X i) *
            ((monomialCoordinateData e i).quotient *
              coordinateReductionProduct e is) =
          ((monomialCoordinateData e i).factor +
            (monomialCoordinateData e i).reduction) *
              coordinateReductionProduct e is by
          simpa [monomialCoordinateData] using hmul,
        coordinateFactorProduct, coordinateReductionProduct]
      have htwo : (2 : TargetPoly n) = 0 := by
        have h := target_add_self_eq_zero n (1 : TargetPoly n)
        calc
          (2 : TargetPoly n) = 1 + 1 := by norm_num
          _ = 0 := h
      ring_nf
      rw [htwo]
      simp only [monomialCoordinateData]
      ac_rfl

theorem coordinateFactorProduct_eq_list_prod {n : ℕ} (e : Fin n →₀ ℕ)
    (is : List (Fin n)) :
    coordinateFactorProduct e is =
      (is.map fun i => (MvPolynomial.X i : TargetPoly n) ^ e i).prod := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [coordinateFactorProduct, ih]

theorem coordinateFactorProduct_univ {n : ℕ} (e : Fin n →₀ ℕ) :
    coordinateFactorProduct e monomialCoordinateList =
      (MvPolynomial.monomial e (1 : ZMod 2) : TargetPoly n) := by
  classical
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype] <;> simp
  rw [coordinateFactorProduct_eq_list_prod, monomialCoordinateList]
  rw [Finset.prod_map_toList]

theorem monomialSourceRepair_zero_of_squarefree {n : ℕ}
    (e : Fin n →₀ ℕ) (is : List (Fin n))
    (hsq : ∀ i ∈ is, e i ≤ 1) :
    monomialSourceRepair e is = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      have hi := hsq i (by simp)
      have hlarge : ¬ 2 ≤ e i := by omega
      have ht := ih (fun j hj => hsq j (by simp [hj]))
      simp [monomialSourceRepair, monomialCoordinateData, hlarge, ht,
        liftTargetPoly]

theorem monomialSourceRepair_boolean {n : ℕ} (e : Fin n →₀ ℕ) :



    zeroSlotEval n (monomialSourceRepair e monomialCoordinateList) = 0 ∧
      generatorSlotEval n (monomialSourceRepair e monomialCoordinateList) =
        (MvPolynomial.monomial e (1 : ZMod 2) : TargetPoly n) +
          squarefreeMonomial e := by
  constructor
  · exact monomialSourceRepair_zero e monomialCoordinateList




  · rw [monomialSourceRepair_generator, coordinateFactorProduct_univ,
      squarefreeMonomial]
noncomputable def exponentListSum {n : ℕ} (e : Fin n →₀ ℕ) :
    List (Fin n) → ℕ := fun is => (is.map e).sum

theorem targetGeomSumAt_totalDegree_le_sub_one {n : ℕ} (i : Fin n)
    (a : ℕ) (ha : 0 < a) :
    (targetGeomSumAt i a).totalDegree ≤ a - 1 := by
  classical
  unfold targetGeomSumAt
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  have hk' : k < a := Finset.mem_range.mp hk
  have hdeg : ((MvPolynomial.X i : TargetPoly n) ^ k).totalDegree = k := by
    simp
  omega

theorem coordinateReductionProduct_totalDegree_le {n : ℕ}
    (e : Fin n →₀ ℕ) (is : List (Fin n)) :
    (coordinateReductionProduct e is).totalDegree ≤ exponentListSum e is := by
  induction is with
  | nil => simp [coordinateReductionProduct, exponentListSum]
  | cons i is ih =>
      calc
        (coordinateReductionProduct e (i :: is)).totalDegree ≤
            (monomialCoordinateData e i).reduction.totalDegree +
              (coordinateReductionProduct e is).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ e i + exponentListSum e is := by
          apply Nat.add_le_add
          · by_cases h : e i = 0
            · simp [monomialCoordinateData, h]
            · have hpos : 1 ≤ e i := by omega
              simp [monomialCoordinateData, h, hpos]
          · exact ih
        _ = exponentListSum e (i :: is) := by
          simp [exponentListSum]
private theorem exponentListSum_eq_zero_iff {n : ℕ}
    (e : Fin n →₀ ℕ) (is : List (Fin n)) :
    exponentListSum e is = 0 ↔ ∀ i ∈ is, e i = 0 := by
  induction is with
  | nil => simp [exponentListSum]
  | cons i is ih =>
      simp only [exponentListSum, List.map_cons, List.sum_cons]
      constructor
      · intro h
        rcases Nat.add_eq_zero.mp h with ⟨hi, ht⟩
        intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact hi
        · exact (ih.mp ht) j hj
      · intro h
        have hi : e i = 0 := h i (by simp)
        have ht : ∀ j ∈ is, e j = 0 := by
          intro j hj
          exact h j (by simp [hj])
        exact Nat.add_eq_zero.mpr ⟨hi, ih.mpr ht⟩

private theorem liftTargetPoly_totalDegree_le {n : ℕ} (p : TargetPoly n) :
    (liftTargetPoly p).totalDegree ≤ p.totalDegree := by
  unfold liftTargetPoly
  exact MvPolynomial.totalDegree_rename_le Sum.inl p
private theorem monomialCoordinateQuotient_totalDegree_le {n : ℕ}
    (e : Fin n →₀ ℕ) (i : Fin n) :
    (monomialCoordinateData e i).quotient.totalDegree ≤ e i - 2 := by
  by_cases h : 2 ≤ e i
  · simp only [monomialCoordinateData, if_pos h]
    have ha : 0 < e i - 1 := by omega
    have hg := targetGeomSumAt_totalDegree_le_sub_one i (e i - 1) ha
    omega
  · have hsmall : e i ≤ 1 := by omega
    simp [monomialCoordinateData, h, hsmall]

theorem monomialSourceRepair_totalDegree_le_sum_sub_one {n : ℕ}
    (e : Fin n →₀ ℕ) (is : List (Fin n)) :
    (monomialSourceRepair e is).totalDegree ≤ exponentListSum e is - 1 := by
  induction is with
  | nil => simp [monomialSourceRepair, exponentListSum]
  | cons i is ih =>
      let first :=
        (MvPolynomial.X (Sum.inr i) : SlotPoly n) *
          liftTargetPoly ((monomialCoordinateData e i).quotient *
            coordinateReductionProduct e is)
      let second :=
        liftTargetPoly ((monomialCoordinateData e i).factor) *
          monomialSourceRepair e is
      have hsum : exponentListSum e (i :: is) =
          e i + exponentListSum e is := by rfl
      have hfirst : first.totalDegree ≤ exponentListSum e (i :: is) - 1 := by
        by_cases hi : 2 ≤ e i
        · have hq := monomialCoordinateQuotient_totalDegree_le e i
          have hr := coordinateReductionProduct_totalDegree_le e is
          have hmul := MvPolynomial.totalDegree_mul
            (MvPolynomial.X (Sum.inr i) : SlotPoly n)
            (liftTargetPoly ((monomialCoordinateData e i).quotient *
              coordinateReductionProduct e is))
          have hinner := MvPolynomial.totalDegree_mul
            ((monomialCoordinateData e i).quotient)
            (coordinateReductionProduct e is)
          have hlift := liftTargetPoly_totalDegree_le
            ((monomialCoordinateData e i).quotient *
              coordinateReductionProduct e is)
          have hslot :
              ((MvPolynomial.X (Sum.inr i) : SlotPoly n)).totalDegree = 1 := by
            simp
          have hterm : first.totalDegree ≤ 1 +
              (liftTargetPoly ((monomialCoordinateData e i).quotient *
                coordinateReductionProduct e is)).totalDegree := by
            simpa [first] using hmul
          have hinner' :
              (liftTargetPoly ((monomialCoordinateData e i).quotient *
                coordinateReductionProduct e is)).totalDegree ≤
                (monomialCoordinateData e i).quotient.totalDegree +
                  (coordinateReductionProduct e is).totalDegree :=
            hlift.trans hinner
          have hq' : (monomialCoordinateData e i).quotient.totalDegree ≤ e i - 2 := hq
          have hr' : (coordinateReductionProduct e is).totalDegree ≤
              exponentListSum e is := hr
          exact hterm.trans (by omega)
        · have hqzero : (monomialCoordinateData e i).quotient = 0 := by
            simp [monomialCoordinateData, hi]
          simp [first, hqzero, liftTargetPoly]
      have hsecond : second.totalDegree ≤ exponentListSum e (i :: is) - 1 := by
        by_cases ht : exponentListSum e is = 0
        · have hsq : ∀ j ∈ is, e j ≤ 1 := by
            intro j hj
            have hz := (exponentListSum_eq_zero_iff e is).mp ht j hj
            simp [hz]
          have hz := monomialSourceRepair_zero_of_squarefree e is hsq
          simp [second, hz, liftTargetPoly]
        · have hfactor : ((monomialCoordinateData e i).factor).totalDegree ≤ e i := by
            simp [monomialCoordinateData]
          have hlift := liftTargetPoly_totalDegree_le
            ((monomialCoordinateData e i).factor)
          have hmul := MvPolynomial.totalDegree_mul
            (liftTargetPoly ((monomialCoordinateData e i).factor))
            (monomialSourceRepair e is)
          have hterm : second.totalDegree ≤
              (liftTargetPoly ((monomialCoordinateData e i).factor)).totalDegree +
                (monomialSourceRepair e is).totalDegree := by
            simpa [second] using hmul
          have htail : (monomialSourceRepair e is).totalDegree ≤
              exponentListSum e is - 1 := ih
          exact hterm.trans (by omega)
      have hadd := MvPolynomial.totalDegree_add first second
      simpa [first, second, monomialSourceRepair] using
        hadd.trans (max_le_iff.mpr ⟨hfirst, hsecond⟩)

/-- Explicit multilinear representative of a polynomial on the Boolean cube. -/
noncomputable def squarefreePart {n : ℕ} (p : TargetPoly n) : TargetPoly n :=
  ∑ e ∈ p.support, MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e

end P06SubfieldNorm

namespace P06GeometricCircuit

open P06TwoTreeCircuit P06TableCircuit P06SubfieldNorm

/-- State wires are t, t^k, and 1+...+t^(k-1), in that order. -/
def start : Table Unit ℕ (Fin 3) :=
  initialTableFrom (Equiv.refl (Fin 3))
    ![.input (), .constant 1, .constant 0]

def doubleFirst {α : Type} (q : Table α ℕ (Fin 3)) : Table α ℕ (Fin 4) :=
  { size := q.size + 4
    program := layerLoop q.program ![.wire (q.output 0),
      .mul (q.output 1) (q.output 1), .mul (q.output 1) (q.output 2),
      .wire (q.output 2)] 4 le_rfl
    output := fun i => Fin.natAdd q.size i }

def doubleSecond {α : Type} (q : Table α ℕ (Fin 4)) : Table α ℕ (Fin 3) :=
  { size := q.size + 3
    program := layerLoop q.program ![.wire (q.output 0), .wire (q.output 1),
      .add (q.output 2) (q.output 3)] 3 le_rfl
    output := fun i => Fin.natAdd q.size i }

def appendBit {α : Type} (bit : Bool) (q : Table α ℕ (Fin 3)) : Table α ℕ (Fin 3) :=
  let s := doubleSecond (doubleFirst q)
  { size := s.size + 3
    program := layerLoop s.program ![.wire (s.output 0),
      if bit then .mul (s.output 1) (s.output 0) else .wire (s.output 1),
      if bit then .add (s.output 2) (s.output 1) else .wire (s.output 2)] 3 le_rfl
    output := fun i => Fin.natAdd s.size i }

def runBits {α : Type} (q : Table α ℕ (Fin 3)) : List Bool → Table α ℕ (Fin 3)
  | [] => q
  | b :: bs => runBits (appendBit b q) bs

def bitValue (n : ℕ) (b : Bool) : ℕ := if b then 2 * n + 1 else 2 * n

def bitsValue (bits : List Bool) : ℕ := bits.foldl bitValue 0

theorem start_value {R : Type} [CommRing R] (t : R) :
    start.value (Nat.castRingHom R) (fun _ => t) 0 = t ∧
    start.value (Nat.castRingHom R) (fun _ => t) 1 = 1 ∧
    start.value (Nat.castRingHom R) (fun _ => t) 2 = 0 := by
  simp [start, initialTableFrom_value, instructionValue]

theorem appendBit_value {α R : Type} [CommRing R] (q : Table α ℕ (Fin 3)) (ρ : α → R)
    (bit : Bool) :
    (appendBit bit q).value (Nat.castRingHom R) ρ 0 = q.value (Nat.castRingHom R) ρ 0 ∧
    (appendBit bit q).value (Nat.castRingHom R) ρ 1 =
      (if bit then q.value (Nat.castRingHom R) ρ 1 ^ 2 * q.value (Nat.castRingHom R) ρ 0
      else q.value (Nat.castRingHom R) ρ 1 ^ 2) ∧
    (appendBit bit q).value (Nat.castRingHom R) ρ 2 =
      (if bit then q.value (Nat.castRingHom R) ρ 1 * q.value (Nat.castRingHom R) ρ 2 +
        q.value (Nat.castRingHom R) ρ 2 + q.value (Nat.castRingHom R) ρ 1 ^ 2
      else q.value (Nat.castRingHom R) ρ 1 * q.value (Nat.castRingHom R) ρ 2 +
        q.value (Nat.castRingHom R) ρ 2) := by
  cases bit <;>
    simp [appendBit, Table.value, layer_output, instructionValue, doubleSecond, doubleFirst, pow_two]

theorem runBits_size {α : Type} (q : Table α ℕ (Fin 3)) (bits : List Bool) :
    (runBits q bits).size = q.size + 10 * bits.length := by
  induction bits generalizing q with
  | nil => simp [runBits]
  | cons b bs ih =>
      rw [runBits, ih]
      simp [appendBit, doubleFirst, doubleSecond]
      omega

theorem geometric_add {R : Type} [CommRing R] (t : R) (a b : ℕ) :
    geometricSeries t (a + b) = geometricSeries t a + t ^ a * geometricSeries t b := by
  simp only [geometricSeries, Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem runBits_value {α R : Type} [CommRing R] (q : Table α ℕ (Fin 3)) (ρ : α → R)
    (t : R) (k : ℕ) (bits : List Bool)
    (h0 : q.value (Nat.castRingHom R) ρ 0 = t)
    (h1 : q.value (Nat.castRingHom R) ρ 1 = t ^ k)
    (h2 : q.value (Nat.castRingHom R) ρ 2 = geometricSeries t k) :
    let n := bits.foldl bitValue k
    (runBits q bits).value (Nat.castRingHom R) ρ 0 = t ∧
    (runBits q bits).value (Nat.castRingHom R) ρ 1 = t ^ n ∧
    (runBits q bits).value (Nat.castRingHom R) ρ 2 = geometricSeries t n := by
  induction bits generalizing q k with
  | nil => simpa [runBits] using And.intro h0 (And.intro h1 h2)
  | cons b bs ih =>
      simp only [List.foldl_cons, runBits]
      apply ih (appendBit b q) (bitValue k b)
      · exact (appendBit_value q ρ b).1.trans h0
      · have h := (appendBit_value q ρ b).2.1
        cases b <;> simp [bitValue, h0, h1, pow_add, pow_mul, mul_comm] at h ⊢ <;> exact h
      · have h := (appendBit_value q ρ b).2.2
        have hdouble : geometricSeries t (2 * k) =
            geometricSeries t k + t ^ k * geometricSeries t k := by
          simpa [two_mul] using geometric_add t k k
        have hsucc : geometricSeries t (2 * k + 1) =
            geometricSeries t k + t ^ k * geometricSeries t k + (t ^ k) ^ 2 := by
          rw [geometric_add t (2 * k) 1, hdouble]
          simp [geometricSeries, pow_mul, Nat.mul_comm]
        cases b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rw [h1, h2] at h
            change (appendBit false q).value (Nat.castRingHom R) ρ 2 =
              geometricSeries t (2 * k)
            rw [hdouble]
            simpa [add_comm] using h
        | true =>
            simp only [↓reduceIte] at h
            rw [h1, h2] at h
            change (appendBit true q).value (Nat.castRingHom R) ρ 2 =
              geometricSeries t (2 * k + 1)
            rw [hsucc]
            simpa [add_comm, add_left_comm, add_assoc] using h

/-- A genuinely shared DAG computes both the exponent and geometric series,
using 3 input/constant nodes plus exactly 10 nodes per supplied binary digit. -/
theorem geometricCircuit_correct {R : Type} [CommRing R] (t : R) (bits : List Bool) :
    (runBits start bits).value (Nat.castRingHom R) (fun _ => t) 1 = t ^ bitsValue bits ∧
    (runBits start bits).value (Nat.castRingHom R) (fun _ => t) 2 =
      geometricSeries t (bitsValue bits) ∧
    (runBits start bits).size = 3 + 10 * bits.length := by
  have hs := start_value t
  have hv := runBits_value start (fun _ => t) t 0 bits hs.1 (by simpa using hs.2.1)
    (by simpa [geometricSeries] using hs.2.2)
  exact ⟨hv.2.1, hv.2.2, by simpa [start, initialTableFrom] using runBits_size start bits⟩

def canonicalBits (e : ℕ) : List Bool :=
  ((Nat.digits 2 e).reverse).map (fun d => decide (d = 1))

theorem bitsValue_reverse_digits (digits : List ℕ) (hd : ∀ d ∈ digits, d < 2) :
    bitsValue (digits.reverse.map (fun d => decide (d = 1))) = Nat.ofDigits 2 digits := by
  induction digits with
  | nil => rfl
  | cons d ds ih =>
      have hd' : d < 2 := hd d (by simp)
      have hds : ∀ x ∈ ds, x < 2 := by
        intro x hx
        exact hd x (by simp [hx])
      unfold bitsValue at ih ⊢
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih hds]
      have hcase : d = 0 ∨ d = 1 := by omega
      rcases hcase with h | h <;> simp [h, bitValue, Nat.ofDigits, Nat.add_comm]

theorem canonicalBits_value (e : ℕ) : bitsValue (canonicalBits e) = e := by
  rw [canonicalBits, bitsValue_reverse_digits, Nat.ofDigits_digits]
  intro d hd
  exact Nat.digits_lt_base (by decide) hd

theorem canonicalBits_length (e : ℕ) :
    (canonicalBits e).length ≤ Nat.log 2 e + 1 := by
  by_cases he : e = 0
  · simp [canonicalBits, he]
  · simp [canonicalBits, Nat.length_digits 2 e (by decide) he]

/-- A construction with at most 3 + 10(log₂(e)+1) nodes. -/
theorem logarithmic_geometricCircuit {R : Type} [CommRing R] (t : R) (e : ℕ) :
    let circuit := runBits start (canonicalBits e)
    circuit.value (Nat.castRingHom R) (fun _ => t) 1 = t ^ e ∧
    circuit.value (Nat.castRingHom R) (fun _ => t) 2 = geometricSeries t e ∧
    circuit.size ≤ 3 + 10 * (Nat.log 2 e + 1) := by
  have h := geometricCircuit_correct t (canonicalBits e)
  have hlen := canonicalBits_length e
  rw [canonicalBits_value] at h
  exact ⟨h.1, h.2.1, by rw [h.2.2]; omega⟩

end P06GeometricCircuit

namespace P06RankedConvolution

open scoped BigOperators
open P06SubsetSweep

variable {n : ℕ} {R : Type*} [CommRing R]

def universePairs (n : ℕ) : Finset (Subsets n × Subsets n) :=
  ((Finset.univ : Subsets n).powerset).product ((Finset.univ : Subsets n).powerset)

def pairWeight (f g : Subsets n → R) (k : ℕ) (p : Subsets n × Subsets n) : R :=
  if p.1.card + p.2.card = k then f p.1 * g p.2 else 0

def unionCoefficient (f g : Subsets n → R) (k : ℕ) (t : Subsets n) : R :=
  ∑ p ∈ (universePairs n).filter (fun p => p.1 ∪ p.2 = t), pairWeight f g k p

def rankedZeta (f : Subsets n → R) (k : ℕ) (s : Subsets n) : R :=
  directZeta Finset.univ (fun a => if a.card = k then f a else 0) s

def rankedProduct (f g : Subsets n → R) (k : ℕ) (s : Subsets n) : R :=
  ∑ i ∈ Finset.range (k + 1), rankedZeta f i s * rankedZeta g (k - i) s

def pairSum (f g : Subsets n → R) (k : ℕ) (s : Subsets n) : R :=
  ∑ p ∈ s.powerset.product s.powerset, pairWeight f g k p

theorem zeta_unionCoefficient (f g : Subsets n → R) (k : ℕ) (s : Subsets n) :
    directZeta Finset.univ (unionCoefficient f g k) s = pairSum f g k s := by
  classical
  rw [directZeta_univ]
  unfold unionCoefficient pairSum
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext p
    simp [universePairs, Finset.union_subset_iff]
  · intro p hp
    rfl

theorem rank_indicator_sum (a b k : ℕ) (x y : R) :
    (∑ i ∈ Finset.range (k + 1),
      (if a = i then x else 0) * (if b = k - i then y else 0)) =
      if a + b = k then x * y else 0 := by
  by_cases ha : a ≤ k
  · have hamem : a ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single a]
    · by_cases hab : a + b = k
      · have hb : b = k - a := by omega
        have hka : a + (k - a) = k := by omega
        simp [hb, hka]
      · have hb : b ≠ k - a := by omega
        simp [hab, hb]
    · intro i hi hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot hamem).elim
  · have hab : a + b ≠ k := by omega
    rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro i hi
    have hai : a ≠ i := by
      have h := Finset.mem_range.mp hi
      omega
    simp [hai]

/-- The rank-wise product is exactly the sum over all pairs with that total rank. -/
theorem rankedProduct_eq_pairSum (f g : Subsets n → R) (k : ℕ) (s : Subsets n) :
    rankedProduct f g k s = pairSum f g k s := by
  classical
  unfold pairSum
  have hprod :
      (∑ p ∈ s.powerset.product s.powerset, pairWeight f g k p) =
        ∑ a ∈ s.powerset, ∑ b ∈ s.powerset, pairWeight f g k (a, b) :=
    Finset.sum_product s.powerset s.powerset (pairWeight f g k)
  rw [hprod, Finset.sum_comm]
  simp only [rankedProduct, rankedZeta, directZeta_univ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [rank_indicator_sum]
  rfl

theorem rankedProduct_eq_zeta_unionCoefficient (f g : Subsets n → R) (k : ℕ) :
    rankedProduct f g k = directZeta Finset.univ (unionCoefficient f g k) := by
  funext s
  rw [rankedProduct_eq_pairSum, zeta_unionCoefficient]

/-- One inverse zeta sweep recovers the rank-filtered union coefficients. -/
theorem inverse_rankedProduct (hchar : ∀ x : R, x + x = 0)
    (f g : Subsets n → R) (k : ℕ) :
    directZeta Finset.univ (rankedProduct f g k) = unionCoefficient f g k := by
  rw [rankedProduct_eq_zeta_unionCoefficient]
  exact directZeta_univ_involutive n hchar (unionCoefficient f g k)

/-- Ordinary disjoint subset convolution. -/
def subsetConvolution (f g : Subsets n → R) (s : Subsets n) : R :=
  ∑ a ∈ s.powerset, f a * g (s \ a)

/-- At rank |s|, a pair with union s has no overlap, so the rank coefficient
is precisely disjoint subset convolution. -/
theorem subsetConvolution_eq_unionCoefficient (f g : Subsets n → R) (s : Subsets n) :
    subsetConvolution f g s = unionCoefficient f g s.card s := by
  classical
  have hfiltered :
      unionCoefficient f g s.card s =
        ∑ p ∈ (universePairs n).filter
          (fun p => p.1 ∪ p.2 = s ∧ p.1.card + p.2.card = s.card),
          f p.1 * g p.2 := by
    unfold unionCoefficient pairWeight
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp [and_comm, and_left_comm, and_assoc]
  rw [hfiltered]
  unfold subsetConvolution
  apply Finset.sum_bij (fun a _ => (a, s \ a))
  · intro a ha
    have hsub : a ⊆ s := Finset.mem_powerset.mp ha
    have hunion : a ∪ (s \ a) = s := Finset.union_sdiff_of_subset hsub
    have hcard := Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint a (s \ a))
    rw [hunion] at hcard
    simp [universePairs, hunion, hcard.symm]
  · intro a ha b hb hab
    exact congrArg Prod.fst hab
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hunion : p.1 ∪ p.2 = s := hp'.2.1
    have hcard : p.1.card + p.2.card = s.card := hp'.2.2
    have hc := Finset.card_union_add_card_inter p.1 p.2
    rw [hunion, hcard] at hc
    have hzero : (p.1 ∩ p.2).card = 0 := by omega
    have hdis : Disjoint p.1 p.2 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
    have hsub : p.1 ⊆ s := by rw [← hunion]; exact Finset.subset_union_left
    have hsecond : s \ p.1 = p.2 := by
      rw [← hunion]
      exact Finset.union_sdiff_cancel_left hdis
    refine ⟨p.1, Finset.mem_powerset.mpr hsub, ?_⟩
    exact Prod.ext rfl hsecond
  · intro a ha
    rfl

/-- Ranked zeta multiplication and its inverse compute the disjoint subset convolution. -/
theorem rankedSubsetConvolution_correct (hchar : ∀ x : R, x + x = 0)
    (f g : Subsets n → R) (s : Subsets n) :
    directZeta Finset.univ (rankedProduct f g s.card) s =
      subsetConvolution f g s := by
  rw [inverse_rankedProduct hchar, ← subsetConvolution_eq_unionCoefficient]

end P06RankedConvolution

namespace P06ComputableIndex

/-- A subset is represented by its finite bit vector. -/
def subsetVector (n : ℕ) : Finset (Fin n) ≃ (Fin n → Fin 2) where
  toFun s i := if i ∈ s then 1 else 0
  invFun f := Finset.univ.filter (fun i => f i = 1)
  left_inv s := by
    ext i
    simp
  right_inv f := by
    funext i
    have hi : f i = 0 ∨ f i = 1 := by
      have hv := (f i).isLt
      have hv' : (f i).val = 0 ∨ (f i).val = 1 := by omega
      rcases hv' with h | h
      · left
        apply Fin.ext
        simpa using h
      · right
        apply Fin.ext
        simpa using h
    rcases hi with h | h <;> simp [h]

def subsetIndex (n : ℕ) : Finset (Fin n) ≃ Fin (2 ^ n) :=
  (subsetVector n).trans (finFunctionFinEquiv (m := 2) (n := n))

def keyIndex (n : ℕ) : (Fin (n + 1) × Finset (Fin n)) ≃ Fin ((n + 1) * 2 ^ n) :=
  (Equiv.prodCongr (Equiv.refl _) (subsetIndex n)).trans finProdFinEquiv

def dualKeyIndex (n : ℕ) :
    ((Bool × Fin (n + 1)) × Finset (Fin n)) ≃ Fin (2 * ((n + 1) * 2 ^ n)) :=
  (((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv).prodCongr
    (subsetIndex n)).trans (finProdFinEquiv.trans (finCongr (by simp [Nat.mul_assoc])))

end P06ComputableIndex

namespace P06RankedCircuit

open P06TwoTreeCircuit P06TableCircuit P06SubsetSweep P06RankedConvolution

abbrev Rank (n : ℕ) := Fin (n + 1)
abbrev Input (n : ℕ) := Bool × Sub n
abbrev DualRank (n : ℕ) := Bool × Rank n
abbrev DualKey (n : ℕ) := DualRank n × Sub n
abbrev Key (n : ℕ) := Rank n × Sub n

def keyCount (n : ℕ) : ℕ := (n + 1) * 2 ^ n

def dualKeyCount (n : ℕ) : ℕ := 2 * keyCount n

def keyIndex (n : ℕ) : Key n ≃ Fin (keyCount n) :=
  P06ComputableIndex.keyIndex n

def dualKeyIndex (n : ℕ) : DualKey n ≃ Fin (dualKeyCount n) :=
  P06ComputableIndex.dualKeyIndex n

def rankSource {n : ℕ} (p : DualKey n) : Instruction (Input n) ℕ 0 :=
  if p.2.card = p.1.2.val then .input (p.1.1, p.2) else .constant 0

def rankInitial (n : ℕ) : Table (Input n) ℕ (DualKey n) :=
  initialTableFrom (dualKeyIndex n) rankSource

theorem rankInitial_value {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (p : DualKey n) :
    (rankInitial n).value (Nat.castRingHom R) ρ p =
      if p.2.card = p.1.2.val then ρ (p.1.1, p.2) else 0 := by
  rw [rankInitial, initialTableFrom_value]
  simp only [rankSource]
  split_ifs <;> simp [instructionValue]

def rankForward (n : ℕ) : Table (Input n) ℕ (DualKey n) :=
  rankedSweep (dualKeyIndex n) (rankInitial n) (List.finRange n)

theorem rankForward_value {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (side : Bool) (k : Rank n) (s : Sub n) :
    (rankForward n).value (Nat.castRingHom R) ρ ((side, k), s) =
      rankedZeta (fun t => ρ (side, t)) k.val s := by
  rw [rankForward, rankedSweep_value]
  have hu : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp
  rw [sweep_eq_directZeta (List.finRange n) (List.nodup_finRange n), hu]
  unfold rankedZeta
  congr 1
  funext t
  exact rankInitial_value ρ ((side, k), t)

theorem rankForward_size (n : ℕ) :
    (rankForward n).size = (n + 1) * dualKeyCount n := by
  simp [rankForward, rankedSweep_size, rankInitial, initialTableFrom,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.add_mul]

/-- Ranked transforms remain shared while products accumulate. -/
structure ProductState (n : ℕ) where
  size : ℕ
  program : OrderedProgram (Input n) ℕ size
  ranked : DualKey n → Fin size
  accumulator : Key n → Fin size

def ProductState.rankedValue {n : ℕ} {R : Type} [CommSemiring R]
    (state : ProductState n) (ρ : Input n → R) (p : DualKey n) : R :=
  state.program.run (Nat.castRingHom R) ρ (state.ranked p)

def ProductState.accumulatorValue {n : ℕ} {R : Type} [CommSemiring R]
    (state : ProductState n) (ρ : Input n → R) (p : Key n) : R :=
  state.program.run (Nat.castRingHom R) ρ (state.accumulator p)

def productInitial (n : ℕ) : ProductState n :=
  let forward := rankForward n
  let zeros : Fin (keyCount n) → Instruction (Input n) ℕ forward.size :=
    fun _ => .constant 0
  { size := forward.size + keyCount n
    program := layerLoop forward.program zeros (keyCount n) le_rfl
    ranked := fun p => Fin.castAdd (keyCount n) (forward.output p)
    accumulator := fun p => Fin.natAdd forward.size (keyIndex n p) }

theorem productInitial_ranked {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (side : Bool) (k : Rank n) (s : Sub n) :
    (productInitial n).rankedValue ρ ((side, k), s) =
      rankedZeta (fun t => ρ (side, t)) k.val s := by
  change (layerLoop (rankForward n).program _ (keyCount n) le_rfl).run
    (Nat.castRingHom R) ρ (Fin.castAdd (keyCount n) ((rankForward n).output ((side, k), s))) = _
  rw [run_layerLoop_prefix]
  exact rankForward_value ρ side k s

theorem productInitial_accumulator {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (p : Key n) :
    (productInitial n).accumulatorValue ρ p = 0 := by
  change (layerLoop (rankForward n).program _ (keyCount n) le_rfl).run
    (Nat.castRingHom R) ρ (Fin.natAdd (rankForward n).size (keyIndex n p)) = _
  rw [layer_output]
  simp [instructionValue]

def complementRank {n : ℕ} (k : Rank n) (i : ℕ) : Rank n :=
  ⟨k.val - i, by have h := k.isLt; omega⟩

def productInstructions {n : ℕ} (state : ProductState n) (i : Rank n) :
    Fin (keyCount n) → Instruction (Input n) ℕ state.size := fun j =>
  let p := (keyIndex n).symm j
  if i.val ≤ p.1.val then
    .mul (state.ranked ((false, i), p.2))
      (state.ranked ((true, complementRank p.1 i.val), p.2))
  else .constant 0

def productStep {n : ℕ} (state : ProductState n) (i : Rank n) :
    ProductState n :=
  let products := layerLoop state.program (productInstructions state i) (keyCount n) le_rfl
  let adds : Fin (keyCount n) → Instruction (Input n) ℕ (state.size + keyCount n) := fun j =>
    let p := (keyIndex n).symm j
    .add (Fin.castAdd (keyCount n) (state.accumulator p))
      (Fin.natAdd state.size (keyIndex n p))
  { size := state.size + keyCount n + keyCount n
    program := layerLoop products adds (keyCount n) le_rfl
    ranked := fun p => Fin.castAdd (keyCount n) (Fin.castAdd (keyCount n) (state.ranked p))
    accumulator := fun p => Fin.natAdd (state.size + keyCount n) (keyIndex n p) }

theorem productStep_ranked {n : ℕ} {R : Type} [CommRing R]
    (state : ProductState n) (i : Rank n) (ρ : Input n → R) (p : DualKey n) :
    (productStep state i).rankedValue ρ p = state.rankedValue ρ p := by
  simp [productStep, ProductState.rankedValue, run_layerLoop_prefix]

theorem productStep_accumulator {n : ℕ} {R : Type} [CommRing R]
    (state : ProductState n) (i : Rank n) (ρ : Input n → R) (p : Key n) :
    (productStep state i).accumulatorValue ρ p =
      state.accumulatorValue ρ p +
        if i.val ≤ p.1.val then
          state.rankedValue ρ ((false, i), p.2) *
            state.rankedValue ρ ((true, complementRank p.1 i.val), p.2)
        else 0 := by
  simp only [productStep, ProductState.accumulatorValue, layer_output,
    Equiv.symm_apply_apply, instructionValue, run_layerLoop_prefix]
  by_cases h : i.val ≤ p.1.val <;>
    simp [productInstructions, instructionValue, ProductState.rankedValue,
      layer_output, h]

noncomputable def productTerm {n : ℕ} {R : Type} [CommRing R]
    (state : ProductState n) (ρ : Input n → R) (p : Key n) (i : Rank n) : R :=
  if i.val ≤ p.1.val then
    state.rankedValue ρ ((false, i), p.2) *
      state.rankedValue ρ ((true, complementRank p.1 i.val), p.2)
  else 0

def productAccumulate {n : ℕ} (state : ProductState n) :
    List (Rank n) → ProductState n
  | [] => state
  | i :: rest => productAccumulate (productStep state i) rest

theorem productAccumulate_accumulator {n : ℕ} {R : Type} [CommRing R]
    (state : ProductState n) (ρ : Input n → R) (indices : List (Rank n)) (p : Key n) :
    (productAccumulate state indices).accumulatorValue ρ p =
      state.accumulatorValue ρ p + (indices.map (productTerm state ρ p)).sum := by
  induction indices generalizing state with
  | nil => simp [productAccumulate]
  | cons i rest ih =>
      rw [productAccumulate, ih, productStep_accumulator]
      simp only [List.map_cons, List.sum_cons]
      have hterm : productTerm (productStep state i) ρ p = productTerm state ρ p := by
        funext j
        simp [productTerm, productStep_ranked]
      rw [hterm]
      unfold productTerm
      ac_rfl

theorem productAccumulate_size {n : ℕ} (state : ProductState n)
    (indices : List (Rank n)) :
    (productAccumulate state indices).size =
      state.size + 2 * indices.length * keyCount n := by
  induction indices generalizing state with
  | nil => simp [productAccumulate]
  | cons i rest ih =>
      rw [productAccumulate, ih]
      simp [productStep, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, two_mul]

def productReady (n : ℕ) : ProductState n :=
  productAccumulate (productInitial n) (List.finRange (n + 1))

theorem productReady_accumulator_list {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (k : Rank n) (s : Sub n) :
    (productReady n).accumulatorValue ρ (k, s) =
      ((List.finRange (n + 1)).map fun i =>
        if i.val ≤ k.val then
          rankedZeta (fun t => ρ (false, t)) i.val s *
            rankedZeta (fun t => ρ (true, t)) (k.val - i.val) s
        else 0).sum := by
  rw [productReady, productAccumulate_accumulator, productInitial_accumulator, zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp [productTerm, productInitial_ranked, complementRank]

theorem productReady_accumulator {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (k : Rank n) (s : Sub n) :
    (productReady n).accumulatorValue ρ (k, s) =
      rankedProduct (fun t => ρ (false, t)) (fun t => ρ (true, t)) k.val s := by
  rw [productReady_accumulator_list]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rw [Finset.sum_fin_eq_sum_range]
  unfold rankedProduct
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (Finset.range_mono (show k.val + 1 ≤ n + 1 by omega)) ?_ ?_
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    simp [show ¬ i ≤ k.val by omega]
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp [show i < n + 1 by omega, show i ≤ k.val by omega]

theorem productReady_size (n : ℕ) :
    (productReady n).size =
      (n + 1) * dualKeyCount n + keyCount n + 2 * (n + 1) * keyCount n := by
  simp [productReady, productAccumulate_size, productInitial, rankForward_size]
def productTable (n : ℕ) : Table (Input n) ℕ (Key n) :=
  { size := (productReady n).size
    program := (productReady n).program
    output := (productReady n).accumulator }

def inverseTable (n : ℕ) : Table (Input n) ℕ (Key n) :=
  rankedSweep (keyIndex n) (productTable n) (List.finRange n)

theorem inverseTable_value {n : ℕ} {R : Type} [CommRing R]
    (ρ : Input n → R) (k : Rank n) (s : Sub n) :
    (inverseTable n).value (Nat.castRingHom R) ρ (k, s) =
      directZeta Finset.univ
        (rankedProduct (fun t => ρ (false, t)) (fun t => ρ (true, t)) k.val) s := by
  rw [inverseTable, rankedSweep_value]
  have hu : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp
  rw [sweep_eq_directZeta (List.finRange n) (List.nodup_finRange n), hu]
  congr 1
  funext t
  exact productReady_accumulator ρ k t

def subsetRank {n : ℕ} (s : Sub n) : Rank n :=
  ⟨s.card, by
    have h : s.card ≤ n := by simpa using Finset.card_le_univ s
    omega⟩

/-- Actual shared ordered DAG computes subset convolution in characteristic two. -/
theorem subsetCircuit_correct {n : ℕ} {R : Type} [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (ρ : Input n → R) (s : Sub n) :
    (inverseTable n).value (Nat.castRingHom R) ρ (subsetRank s, s) =
      subsetConvolution (fun t => ρ (false, t)) (fun t => ρ (true, t)) s := by
  rw [inverseTable_value]
  exact rankedSubsetConvolution_correct hchar _ _ s

/-- Input, constant, wire, addition, and multiplication nodes are all counted. -/
theorem subsetCircuit_size (n : ℕ) :
    (inverseTable n).size = 5 * (n + 1) ^ 2 * 2 ^ n := by
  rw [inverseTable, rankedSweep_size]
  change (productReady n).size + (List.finRange n).length * keyCount n = _
  rw [productReady_size]
  simp only [List.length_finRange, dualKeyCount, keyCount]
  ring

end P06RankedCircuit

namespace P06ComposedConvolution

open P06TwoTreeCircuit P06TableCircuit P06RankedCircuit P06RankedConvolution

def extendTable {α β C ι κ : Type} (bank : Table α C κ)
    (select : β → κ) (next : Table β C ι) : Table α C (κ ⊕ ι) where
  size := bank.size + next.size
  program := OrderedProgram.substituteProgram bank.program (fun b => bank.output (select b)) next.program
  output := Sum.elim (fun k => Fin.castAdd next.size (bank.output k))
    (fun i => Fin.natAdd bank.size (next.output i))

theorem extendTable_old {α β C ι κ R : Type} [CommSemiring C] [CommSemiring R]
    (bank : Table α C κ) (select : β → κ) (next : Table β C ι)
    (coeff : C →+* R) (ρ : α → R) (k : κ) :
    (extendTable bank select next).value coeff ρ (Sum.inl k) = bank.value coeff ρ k := by
  exact OrderedProgram.run_substitute_prefix bank.program _ next.program coeff ρ (bank.output k)

theorem extendTable_new {α β C ι κ R : Type} [CommSemiring C] [CommSemiring R]
    (bank : Table α C κ) (select : β → κ) (next : Table β C ι)
    (coeff : C →+* R) (ρ : α → R) (i : ι) :
    (extendTable bank select next).value coeff ρ (Sum.inr i) =
      next.value coeff (fun b => bank.value coeff ρ (select b)) i := by
  exact OrderedProgram.run_substitute bank.program (bank.output ∘ select) next.program coeff ρ
    (next.output i)

def subsetTable (r : ℕ) : Table (Input r) ℕ (Sub r) where
  size := (inverseTable r).size
  program := (inverseTable r).program
  output s := (inverseTable r).output (subsetRank s, s)

theorem subsetTable_correct {r : ℕ} {R : Type} [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (ρ : Input r → R) (s : Sub r) :
    (subsetTable r).value (Nat.castRingHom R) ρ s =
      subsetConvolution (fun t => ρ (false, t)) (fun t => ρ (true, t)) s := by
  exact subsetCircuit_correct hchar ρ s

theorem subsetTable_size (r : ℕ) : (subsetTable r).size = 5 * (r + 1) ^ 2 * 2 ^ r :=
  subsetCircuit_size r

def appendConvolution {α κ : Type} {r : ℕ} (bank : Table α ℕ κ)
    (left right : Sub r → κ) : Table α ℕ (κ ⊕ Sub r) :=
  extendTable bank (fun p => if p.1 then right p.2 else left p.2) (subsetTable r)

theorem appendConvolution_old {α κ R : Type} [CommRing R] {r : ℕ}
    (bank : Table α ℕ κ) (left right : Sub r → κ)
    (ρ : α → R) (k : κ) :
    (appendConvolution bank left right).value (Nat.castRingHom R) ρ (Sum.inl k) =
      bank.value (Nat.castRingHom R) ρ k := by
  exact extendTable_old bank _ (subsetTable r) (Nat.castRingHom R) ρ k

theorem appendConvolution_new {α κ R : Type} [CommRing R] {r : ℕ}
    (hchar : ∀ x : R, x + x = 0) (bank : Table α ℕ κ)
    (left right : Sub r → κ) (ρ : α → R) (s : Sub r) :
    (appendConvolution bank left right).value (Nat.castRingHom R) ρ (Sum.inr s) =
      subsetConvolution
        (fun t => bank.value (Nat.castRingHom R) ρ (left t))
        (fun t => bank.value (Nat.castRingHom R) ρ (right t)) s := by
  rw [appendConvolution, extendTable_new, subsetTable_correct hchar]
  rfl

theorem appendConvolution_size {α κ : Type} {r : ℕ}
    (bank : Table α ℕ κ) (left right : Sub r → κ) :
    (appendConvolution bank left right).size = bank.size + 5 * (r + 1) ^ 2 * 2 ^ r := by
  simp [appendConvolution, extendTable, subsetTable_size]

end P06ComposedConvolution

namespace P06GeometricCircuitBridge

open P06TwoTreeCircuit P06TableCircuit P06GeometricCircuit P06SubfieldNorm
  P06ComposedConvolution

/-- Append a logarithmic geometric-series DAG to an existing shared bank,
then multiply its result by a banked repair. Input wires and wire-copy nodes
are all included in the stated size bound. -/
def appendPowerRepair {α κ : Type} (bank : Table α ℕ κ) (target repair : κ) (e : ℕ) :
    Table α ℕ Unit :=
  let extended := extendTable bank (fun (_ : Unit) => target)
    (runBits start (canonicalBits e))
  { size := extended.size + 1
    program := .snoc extended.program (.mul (extended.output (Sum.inl repair))
      (extended.output (Sum.inr 2)))
    output := fun _ => Fin.last extended.size }

theorem appendPowerRepair_value {α κ R : Type} [CommRing R] (bank : Table α ℕ κ)
    (target repair : κ) (e : ℕ) (ρ : α → R) :
    (appendPowerRepair bank target repair e).value (Nat.castRingHom R) ρ () =
      bank.value (Nat.castRingHom R) ρ repair *
        geometricSeries (bank.value (Nat.castRingHom R) ρ target) e := by
  unfold appendPowerRepair Table.value
  simp only [OrderedProgram.run, Fin.lastCases_last]
  change (extendTable bank (fun (_ : Unit) => target) (runBits start (canonicalBits e))).value
      (Nat.castRingHom R) ρ (Sum.inl repair) *
    (extendTable bank (fun (_ : Unit) => target) (runBits start (canonicalBits e))).value
      (Nat.castRingHom R) ρ (Sum.inr 2) = _
  rw [extendTable_old, extendTable_new]
  exact congrArg (fun s => bank.value (Nat.castRingHom R) ρ repair * s)
    ((logarithmic_geometricCircuit (bank.value (Nat.castRingHom R) ρ target) e).2.1)

theorem appendPowerRepair_size {α κ : Type} (bank : Table α ℕ κ)
    (target repair : κ) (e : ℕ) :
    (appendPowerRepair bank target repair e).size ≤
      bank.size + 4 + 10 * (Nat.log 2 e + 1) := by
  have h := (logarithmic_geometricCircuit (R := ℤ) 0 e).2.2
  change (runBits start (canonicalBits e)).size ≤ _ at h
  simp only [appendPowerRepair, extendTable]
  omega

end P06GeometricCircuitBridge

namespace P06SlotLinearity

open P06SubfieldNorm MvPolynomial

noncomputable section

theorem slotForm_zero {n : ℕ} : slotForm (fun _ : Fin n => 0) = 0 := by
  simp [slotForm, liftTargetPoly]

theorem slotForm_add {n : ℕ} (c d : Fin n → TargetPoly n) :
    slotForm (fun i => c i + d i) = slotForm c + slotForm d := by
  simp [slotForm, liftTargetPoly, map_add, mul_add, Finset.sum_add_distrib]

theorem slotForm_scale {n : ℕ} (a : TargetPoly n) (c : Fin n → TargetPoly n) :
    slotForm (fun i => a * c i) = liftTargetPoly a * slotForm c := by
  simp only [slotForm, Finset.mul_sum, liftTargetPoly, map_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem slotForm_single {n : ℕ} (i : Fin n) (a : TargetPoly n) :
    slotForm (fun j => if j = i then a else 0) =
      (X (Sum.inr i) : SlotPoly n) * liftTargetPoly a := by
  classical
  simp only [slotForm, liftTargetPoly, apply_ite, map_zero, mul_ite, mul_zero]
  simp

theorem slotLinear_zero {n : ℕ} : SlotLinear (0 : SlotPoly n) :=
  ⟨fun _ => 0, slotForm_zero.symm⟩

theorem slotLinear_add {n : ℕ} {a b : SlotPoly n}
    (ha : SlotLinear a) (hb : SlotLinear b) : SlotLinear (a + b) := by
  rcases ha with ⟨ca, rfl⟩
  rcases hb with ⟨cb, rfl⟩
  exact ⟨fun i => ca i + cb i, (slotForm_add ca cb).symm⟩

theorem slotLinear_scale {n : ℕ} (a : TargetPoly n) {p : SlotPoly n}
    (hp : SlotLinear p) : SlotLinear (liftTargetPoly a * p) := by
  rcases hp with ⟨c, rfl⟩
  exact ⟨fun i => a * c i, (slotForm_scale a c).symm⟩

theorem slotLinear_single {n : ℕ} (i : Fin n) (a : TargetPoly n) :
    SlotLinear ((X (Sum.inr i) : SlotPoly n) * liftTargetPoly a) := by
  exact ⟨fun j => if j = i then a else 0, (slotForm_single i a).symm⟩

theorem monomialRepair_slotLinear {n : ℕ} (e : Fin n →₀ ℕ) (is : List (Fin n)) :
    SlotLinear (monomialSourceRepair e is) := by
  induction is with
  | nil => simpa [monomialSourceRepair] using (slotLinear_zero (n := n))
  | cons i is ih =>
      simpa only [monomialSourceRepair] using
        slotLinear_add
          (slotLinear_single i ((monomialCoordinateData e i).quotient *
            coordinateReductionProduct e is))
          (slotLinear_scale ((monomialCoordinateData e i).factor) ih)

end
end P06SlotLinearity

namespace P06FieldSlotRepair

open P06SubfieldNorm P06SlotLinearity MvPolynomial

noncomputable section

variable (K : Type*) [Field K] [CharP K 2]

theorem zero_mapSlot {n : ℕ} (p : SlotPoly n) :
    fieldZeroEval K n (mapSlot K p) = mapTarget K (zeroSlotEval n p) := by
  change MvPolynomial.bind₁ (fieldZeroMap K n) (MvPolynomial.map (baseMap K) p) =
    MvPolynomial.map (baseMap K) (MvPolynomial.bind₁ (sourceZeroMap n) p)
  rw [MvPolynomial.map_bind₁]
  have hf : (fun i => MvPolynomial.map (baseMap K) (sourceZeroMap n i)) =
      fieldZeroMap K n := by
    funext i
    cases i <;> simp [sourceZeroMap, fieldZeroMap]
  rw [hf]

theorem generator_mapSlot {n : ℕ} (p : SlotPoly n) :
    fieldGeneratorEval K n (mapSlot K p) = mapTarget K (generatorSlotEval n p) := by
  change MvPolynomial.bind₁ (fieldGeneratorMap K n) (MvPolynomial.map (baseMap K) p) =
    MvPolynomial.map (baseMap K) (MvPolynomial.bind₁ (sourceGeneratorMap n) p)
  rw [MvPolynomial.map_bind₁]
  have hf : (fun i => MvPolynomial.map (baseMap K) (sourceGeneratorMap n i)) =
      fieldGeneratorMap K n := by
    funext i
    cases i <;> simp [sourceGeneratorMap, fieldGeneratorMap]
  rw [hf]

theorem fieldMonomialRepair_zero {n : ℕ} (e : Fin n →₀ ℕ) :
    fieldZeroEval K n (fieldMonomialRepair K e) = 0 := by
  rw [fieldMonomialRepair, zero_mapSlot, (monomialSourceRepair_boolean e).1]
  simp [mapTarget]

theorem fieldMonomialRepair_generator {n : ℕ} (e : Fin n →₀ ℕ) :
    fieldGeneratorEval K n (fieldMonomialRepair K e) =
      MvPolynomial.monomial e (1 : K) + fieldMonomialReduced K e := by
  rw [fieldMonomialRepair, generator_mapSlot, (monomialSourceRepair_boolean e).2]
  simp [mapTarget, fieldMonomialReduced]

theorem fieldRepair_zero {n : ℕ} (p : FieldTarget K n) :
    fieldZeroEval K n (fieldRepair K p) = 0 := by
  simp [fieldRepair, map_sum, map_mul, fieldMonomialRepair_zero]

@[simp] theorem fieldGeneratorEval_C {n : ℕ} (c : K) :
    fieldGeneratorEval K n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [fieldGeneratorEval]

theorem fieldRepair_generator {n : ℕ} (p : FieldTarget K n) :
    fieldGeneratorEval K n (fieldRepair K p) = p + fieldSquarefree K p := by
  classical
  unfold fieldRepair fieldSquarefree
  rw [map_sum]
  simp only [map_mul, fieldGeneratorEval_C, fieldMonomialRepair_generator]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  have hrepr : p = ∑ e ∈ p.support,
      MvPolynomial.monomial e (MvPolynomial.coeff e p) := p.as_sum
  have hsum : (∑ e ∈ p.support,
      MvPolynomial.C (MvPolynomial.coeff e p) * MvPolynomial.monomial e (1 : K)) = p := by
    calc
      _ = ∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p) := by
        apply Finset.sum_congr rfl
        intro e he
        simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      _ = p := hrepr.symm
  rw [hsum]

theorem fieldSlotLinear_map {n : ℕ} {p : SlotPoly n} (hp : SlotLinear p) :
    FieldSlotLinear K (mapSlot K p) := by
  obtain ⟨coeff, hp⟩ := hp
  rw [hp]
  refine ⟨fun i => mapTarget K (coeff i), ?_⟩
  simp [mapSlot, slotForm, fieldSlotForm, fieldLift, mapTarget, liftTargetPoly,
    map_sum, map_mul, MvPolynomial.map_rename]

theorem fieldRepair_slotLinear {n : ℕ} (p : FieldTarget K n) :
    FieldSlotLinear K (fieldRepair K p) := by
  classical
  unfold fieldRepair
  apply Finset.sum_induction _ (fun x => FieldSlotLinear K x)
  · intro x y hx hy
    exact fieldSlotLinear_add K hx hy
  · exact fieldSlotLinear_zero K
  · intro e he
    simpa [fieldLift, fieldMonomialRepair] using fieldSlotLinear_scale K (MvPolynomial.C (MvPolynomial.coeff e p))
      (fieldSlotLinear_map K (monomialRepair_slotLinear e monomialCoordinateList))

theorem totalDegree_map_le {ι : Type*} [DecidableEq ι]
    {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial ι R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  change (MvPolynomial.map f p).support.sup (fun e => e.sum fun _ v => v) ≤
    p.support.sup (fun e => e.sum fun _ v => v)
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

private theorem exponentListSum_univ_eq_sum {n : ℕ} (e : Fin n →₀ ℕ) :
    exponentListSum e monomialCoordinateList = e.sum fun _ v => v := by
  calc
    exponentListSum e monomialCoordinateList =
        Finset.univ.sum fun i : Fin n => e i := by
          simp [exponentListSum, monomialCoordinateList, Finset.sum_map_toList]
    _ = e.sum fun _ v => v := by
      symm
      exact Finsupp.sum_fintype e (fun _ v => v) (by intro i; rfl)

theorem fieldRepair_totalDegree {n : ℕ} (p : FieldTarget K n) :
    (fieldRepair K p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  unfold fieldRepair
  have hsum (s : Finset (Fin n →₀ ℕ))
      (f : (Fin n →₀ ℕ) → FieldSource K n) (d : ℕ)
      (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
      (∑ i ∈ s, f i).totalDegree ≤ d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · exact h a (by simp)
      · apply ih
        intro i hi
        exact h i (by simp [hi])
  apply hsum
  intro e he
  have hedeg : exponentListSum e monomialCoordinateList ≤ p.totalDegree := by
    rw [exponentListSum_univ_eq_sum]
    change e.sum (fun _ v => v) ≤
      p.support.sup (fun s => s.sum fun _ v => v)
    exact Finset.le_sup (α := ℕ) (s := p.support)
      (f := fun s : Fin n →₀ ℕ => s.sum fun _ v => v) he
  have hmap : (fieldMonomialRepair K e).totalDegree ≤
      (monomialSourceRepair e monomialCoordinateList).totalDegree := by
    exact totalDegree_map_le (baseMap K) _
  have hrepair := monomialSourceRepair_totalDegree_le_sum_sub_one
    e monomialCoordinateList
  have hmul := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (MvPolynomial.coeff e p)) (fieldMonomialRepair K e)
  have hC : (MvPolynomial.C (MvPolynomial.coeff e p) : FieldSource K n).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  omega

end
end P06FieldSlotRepair

namespace P06PowerRepairBinaryBridge

open MvPolynomial P06TwoTreeCircuit P06TableCircuit P06GeometricCircuitBridge
  P06SubfieldNorm P06FieldSlotRepair P06SlotLinearity

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

theorem mapSlot_lift {n : ℕ} (p : TargetPoly n) :
    mapSlot K (liftTargetPoly p) = fieldLift K (mapTarget K p) := by
  simp [mapSlot, liftTargetPoly, fieldLift, mapTarget, MvPolynomial.map_rename]

theorem mapSlot_geometric_lift {n : ℕ} (p : TargetPoly n) (e : ℕ) :
    mapSlot K (liftTargetPoly (geometricSeries p e)) =
      geometricSeries (fieldLift K (mapTarget K p)) e := by
  rw [mapSlot_lift]
  have h₁ := map_geometricSeries (MvPolynomial.map (σ := Fin n) (baseMap K)) p e
  have h₂ := map_geometricSeries
    (MvPolynomial.rename (Sum.inl : Fin n → SlotVars n)).toRingHom (mapTarget K p) e
  change mapTarget K (geometricSeries p e) = geometricSeries (mapTarget K p) e at h₁
  change fieldLift K (geometricSeries (mapTarget K p) e) =
    geometricSeries (fieldLift K (mapTarget K p)) e at h₂
  rw [h₁, h₂]

/-- If the original field-level bank outputs a binary-descended repair and
norm, the appended ordinary DAG computes that binary repair multiplied by the
balanced geometric sum, after embedding coefficients in K. This does not by
itself supply a binary coordinate circuit for arbitrary K-gates. -/
theorem appendPowerRepair_binary_value {α κ : Type} {n : ℕ}
    (bank : Table α ℕ κ) (target repair : κ) (e : ℕ) (ρ : α → FieldSource K n)
    (p : TargetPoly n) (q : SlotPoly n)
    (htarget : bank.value (Nat.castRingHom (FieldSource K n)) ρ target = fieldLift K (mapTarget K p))
    (hrepair : bank.value (Nat.castRingHom (FieldSource K n)) ρ repair = mapSlot K q) :
    (appendPowerRepair bank target repair e).value (Nat.castRingHom (FieldSource K n)) ρ () =
      mapSlot K (q * liftTargetPoly (geometricSeries p e)) := by
  rw [appendPowerRepair_value, htarget, hrepair]
  change mapSlot K q * geometricSeries (fieldLift K (mapTarget K p)) e =
    MvPolynomial.map (baseMap K) (q * liftTargetPoly (geometricSeries p e))
  rw [map_mul]
  change mapSlot K q * geometricSeries (fieldLift K (mapTarget K p)) e =
    mapSlot K q * mapSlot K (liftTargetPoly (geometricSeries p e))
  rw [mapSlot_geometric_lift]

end
end P06PowerRepairBinaryBridge

namespace P06BlockMerge

open P06RankedConvolution

def State.Valid {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) (state : State r A T) : Prop :=
  ∀ s, ctx.zeroEval (state.repair s) = 0 ∧
    ctx.boolEval (state.repair s) = state.raw s + state.reduced s ∧
    ctx.linear (state.repair s)

/-- One disjoint-label block merge. All products with a repair use only one repair factor. -/
noncomputable def merge {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) (old localState : State r A T) : State r A T where
  raw := subsetConvolution old.raw localState.raw
  reduced := subsetConvolution old.reduced localState.reduced
  repair s := ∑ u ∈ s.powerset,
    (old.repair u * ctx.embed (localState.raw (s \ u)) +
      ctx.embed (old.reduced u) * localState.repair (s \ u))

private theorem cancel_middle {T : Type} [CommRing T]
    (hchar : ∀ t : T, t + t = 0) (p u q v : T) :
    (p + u) * q + u * (q + v) = p * q + u * v := by
  calc
    (p + u) * q + u * (q + v) = p * q + (u * q + u * q) + u * v := by ring
    _ = p * q + u * v := by rw [hchar]; simp

/-- The merge preserves both literal source-substitution identities and slot-linearity. -/
theorem merge_valid {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) {old localState : State r A T}
    (hold : old.Valid ctx) (hlocal : localState.Valid ctx) :
    (merge ctx old localState).Valid ctx := by
  classical
  intro s
  constructor
  · simp only [merge, map_sum, map_add, map_mul, ctx.zero_embed]
    apply Finset.sum_eq_zero
    intro u hu
    rw [(hold u).1, (hlocal (s \ u)).1]
    simp
  constructor
  · simp only [merge, map_sum, map_add, map_mul, ctx.bool_embed,
      subsetConvolution, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [(hold u).2.1, (hlocal (s \ u)).2.1]
    exact cancel_middle ctx.char_two _ _ _ _
  · change ctx.linear (∑ u ∈ s.powerset,
      (old.repair u * ctx.embed (localState.raw (s \ u)) +
        ctx.embed (old.reduced u) * localState.repair (s \ u)))
    apply Finset.sum_induction _ ctx.linear
    · intro a b ha hb
      exact ctx.linear_add ha hb
    · exact ctx.linear_zero
    · intro u hu
      apply ctx.linear_add
      · simpa [mul_comm] using ctx.linear_scale (localState.raw (s \ u)) (hold u).2.2
      · exact ctx.linear_scale (old.reduced u) (hlocal (s \ u)).2.2

end P06BlockMerge

namespace P06MergeCircuit

open P06TwoTreeCircuit P06TableCircuit P06RankedCircuit P06RankedConvolution
  P06ComposedConvolution P06BlockMerge

abbrev InputKey (r : ℕ) := Fin 6 × Sub r

def inputKeyIndex (r : ℕ) : InputKey r ≃ Fin (6 * 2 ^ r) :=
  (Equiv.prodCongr (Equiv.refl _) (P06ComputableIndex.subsetIndex r)).trans finProdFinEquiv

def inputs (r : ℕ) : Table (InputKey r) ℕ (InputKey r) :=
  initialTable (inputKeyIndex r)

def step1 (r : ℕ) := appendConvolution (inputs r) (fun s => (0, s)) (fun s => (1, s))
def step2 (r : ℕ) := appendConvolution (step1 r)
  (fun s => Sum.inl (2, s)) (fun s => Sum.inl (3, s))
def step3 (r : ℕ) := appendConvolution (step2 r)
  (fun s => Sum.inl (Sum.inl (4, s))) (fun s => Sum.inl (Sum.inl (1, s)))
def step4 (r : ℕ) := appendConvolution (step3 r)
  (fun s => Sum.inl (Sum.inl (Sum.inl (2, s))))
  (fun s => Sum.inl (Sum.inl (Sum.inl (5, s))))

def mergeCircuit (r : ℕ) : Table (InputKey r) ℕ (Output × Sub r) :=
  let base := step4 r
  let ops : Fin (2 ^ r) → Instruction (InputKey r) ℕ base.size := fun i =>
    let s := (P06ComputableIndex.subsetIndex r).symm i
    .add (base.output (Sum.inl (Sum.inr s))) (base.output (Sum.inr s))
  { size := base.size + 2 ^ r
    program := layerLoop base.program ops (2 ^ r) le_rfl
    output := fun p => match p with
      | (.raw, s) => Fin.castAdd (2 ^ r) (base.output (Sum.inl (Sum.inl (Sum.inl (Sum.inr s)))))
      | (.reduced, s) => Fin.castAdd (2 ^ r) (base.output (Sum.inl (Sum.inl (Sum.inr s))))
      | (.repair, s) => Fin.natAdd base.size (P06ComputableIndex.subsetIndex r s) }

theorem mergeCircuit_size (r : ℕ) :
    (mergeCircuit r).size = (20 * (r + 1) ^ 2 + 7) * 2 ^ r := by
  simp [mergeCircuit, step4, step3, step2, step1, appendConvolution_size,
    inputs, initialTable]
  ring

theorem mergeCircuit_raw {r : ℕ} {R : Type} [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (ρ : InputKey r → R) (s : Sub r) :
    (mergeCircuit r).value (Nat.castRingHom R) ρ (.raw, s) =
      subsetConvolution (fun t => ρ (0, t)) (fun t => ρ (1, t)) s := by
  change (layerLoop (step4 r).program _ _ le_rfl).run (Nat.castRingHom R) ρ
    (Fin.castAdd _ ((step4 r).output (Sum.inl (Sum.inl (Sum.inl (Sum.inr s)))))) = _
  rw [run_layerLoop_prefix]
  change (step4 r).value (Nat.castRingHom R) ρ (Sum.inl (Sum.inl (Sum.inl (Sum.inr s)))) = _
  rw [step4, appendConvolution_old, step3, appendConvolution_old,
    step2, appendConvolution_old, step1, appendConvolution_new hchar]
  congr 1 <;> funext t <;> exact initialize_value (inputKeyIndex r) (Nat.castRingHom R) ρ _

theorem mergeCircuit_reduced {r : ℕ} {R : Type} [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (ρ : InputKey r → R) (s : Sub r) :
    (mergeCircuit r).value (Nat.castRingHom R) ρ (.reduced, s) =
      subsetConvolution (fun t => ρ (2, t)) (fun t => ρ (3, t)) s := by
  change (layerLoop (step4 r).program _ _ le_rfl).run (Nat.castRingHom R) ρ
    (Fin.castAdd _ ((step4 r).output (Sum.inl (Sum.inl (Sum.inr s))))) = _
  rw [run_layerLoop_prefix]
  change (step4 r).value (Nat.castRingHom R) ρ (Sum.inl (Sum.inl (Sum.inr s))) = _
  rw [step4, appendConvolution_old, step3, appendConvolution_old,
    step2, appendConvolution_new hchar]
  congr 1 <;> funext t <;>
    rw [step1, appendConvolution_old] <;>
    exact initialize_value (inputKeyIndex r) (Nat.castRingHom R) ρ _

theorem mergeCircuit_repair {r : ℕ} {R : Type} [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (ρ : InputKey r → R) (s : Sub r) :
    (mergeCircuit r).value (Nat.castRingHom R) ρ (.repair, s) =
      subsetConvolution (fun t => ρ (4, t)) (fun t => ρ (1, t)) s +
      subsetConvolution (fun t => ρ (2, t)) (fun t => ρ (5, t)) s := by
  change (layerLoop (step4 r).program _ _ le_rfl).run (Nat.castRingHom R) ρ
    (Fin.natAdd (step4 r).size (P06ComputableIndex.subsetIndex r s)) = _
  rw [layer_output]
  simp only [Equiv.symm_apply_apply, instructionValue]
  change (step4 r).value (Nat.castRingHom R) ρ (Sum.inl (Sum.inr s)) +
      (step4 r).value (Nat.castRingHom R) ρ (Sum.inr s) = _
  rw [step4, appendConvolution_old, step3, appendConvolution_new hchar,
    appendConvolution_new hchar]
  congr 1
  · congr 1 <;> funext t <;>
      rw [step2, appendConvolution_old, step1, appendConvolution_old] <;>
      exact initialize_value (inputKeyIndex r) (Nat.castRingHom R) ρ _
  · congr 1 <;> funext t <;>
      rw [appendConvolution_old, step2, appendConvolution_old,
        step1, appendConvolution_old] <;>
      exact initialize_value (inputKeyIndex r) (Nat.castRingHom R) ρ _

def stateInputs {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) (old localState : State r A T) : InputKey r → A
  | (i, s) =>
      if i = 0 then ctx.embed (old.raw s)
      else if i = 1 then ctx.embed (localState.raw s)
      else if i = 2 then ctx.embed (old.reduced s)
      else if i = 3 then ctx.embed (localState.reduced s)
      else if i = 4 then old.repair s
      else localState.repair s

/-- All three outputs of the actual shared DAG implement the ordinary
source-ring merge, not just its numerical values on Boolean assignments. -/
theorem mergeCircuit_state {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (hchar : ∀ x : A, x + x = 0) (ctx : RepairContext A T)
    (old localState : State r A T) (s : Sub r) :
    let vals := (mergeCircuit r).value (Nat.castRingHom A) (stateInputs ctx old localState)
    vals (.raw, s) = ctx.embed ((merge ctx old localState).raw s) ∧
    vals (.reduced, s) = ctx.embed ((merge ctx old localState).reduced s) ∧
    vals (.repair, s) = (merge ctx old localState).repair s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mergeCircuit_raw hchar]
    simp [stateInputs, merge, subsetConvolution, map_sum, map_mul]
  · rw [mergeCircuit_reduced hchar]
    simp [stateInputs, merge, subsetConvolution, map_sum, map_mul]
  · rw [mergeCircuit_repair hchar]
    simp [stateInputs, merge, subsetConvolution, ← Finset.sum_add_distrib]

end P06MergeCircuit

namespace P06IteratedMergeCircuit

open P06TwoTreeCircuit P06TableCircuit P06RankedCircuit P06RankedConvolution
  P06ComposedConvolution P06BlockMerge P06MergeCircuit

def stepInput {κ : Type} {r : ℕ} (selector : Output × Sub r → κ) :
    InputKey r → κ ⊕ (Output × Sub r)
  | (i, s) =>
      if i = 0 then Sum.inr (.raw, s)
      else if i = 1 then Sum.inl (selector (.raw, s))
      else if i = 2 then Sum.inr (.reduced, s)
      else if i = 3 then Sum.inl (selector (.reduced, s))
      else if i = 4 then Sum.inr (.repair, s)
      else Sum.inl (selector (.repair, s))

def mergeStep {α κ : Type} {r : ℕ} (bank : Table α ℕ (κ ⊕ (Output × Sub r)))
    (selector : Output × Sub r → κ) : Table α ℕ (κ ⊕ (Output × Sub r)) :=
  let extended := extendTable bank (stepInput selector) (mergeCircuit r)
  { size := extended.size
    program := extended.program
    output := Sum.elim (fun k => extended.output (Sum.inl (Sum.inl k)))
      (fun x => extended.output (Sum.inr x)) }

theorem mergeStep_size {α κ : Type} {r : ℕ}
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (selector : Output × Sub r → κ) :
    (mergeStep bank selector).size = bank.size + (20 * (r + 1) ^ 2 + 7) * 2 ^ r := by
  simp [mergeStep, extendTable, mergeCircuit_size]

theorem mergeStep_external {α κ R : Type} [CommRing R] {r : ℕ}
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (selector : Output × Sub r → κ)
    (ρ : α → R) (k : κ) :
    (mergeStep bank selector).value (Nat.castRingHom R) ρ (Sum.inl k) =
      bank.value (Nat.castRingHom R) ρ (Sum.inl k) := by
  exact extendTable_old bank (stepInput selector) (mergeCircuit r) (Nat.castRingHom R) ρ _

theorem mergeStep_current {α κ R : Type} [CommRing R] {r : ℕ}
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (selector : Output × Sub r → κ)
    (ρ : α → R) (x : Output × Sub r) :
    (mergeStep bank selector).value (Nat.castRingHom R) ρ (Sum.inr x) =
      (mergeCircuit r).value (Nat.castRingHom R)
        (fun p => bank.value (Nat.castRingHom R) ρ (stepInput selector p)) x := by
  exact extendTable_new bank (stepInput selector) (mergeCircuit r) (Nat.castRingHom R) ρ x

theorem mergeStep_state {α κ A T : Type} [CommRing A] [CommRing T] {r : ℕ}
    (hchar : ∀ x : A, x + x = 0) (ctx : RepairContext A T)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (selector : Output × Sub r → κ)
    (ρ : α → A) (old next : State r A T)
    (hold : ∀ x, bank.value (Nat.castRingHom A) ρ (Sum.inr x) = stateOutput ctx old x)
    (hlocal : ∀ x, bank.value (Nat.castRingHom A) ρ (Sum.inl (selector x)) = stateOutput ctx next x)
    (x : Output × Sub r) :
    (mergeStep bank selector).value (Nat.castRingHom A) ρ (Sum.inr x) =
      stateOutput ctx (merge ctx old next) x := by
  rw [mergeStep_current]
  have heq : (fun p => bank.value (Nat.castRingHom A) ρ (stepInput selector p)) =
      stateInputs ctx old next := by
    funext p
    rcases p with ⟨i, s⟩
    fin_cases i <;> simp [stepInput, stateInputs, hold, hlocal, stateOutput]
  rw [heq]
  rcases x with ⟨o, s⟩
  have h := mergeCircuit_state hchar ctx old next s
  cases o with
  | raw => exact h.1
  | reduced => exact h.2.1
  | repair => exact h.2.2

def runMerges {α κ : Type} {r : ℕ} (bank : Table α ℕ (κ ⊕ (Output × Sub r))) :
    List (Output × Sub r → κ) → Table α ℕ (κ ⊕ (Output × Sub r))
  | [] => bank
  | selector :: rest => runMerges (mergeStep bank selector) rest

theorem runMerges_size {α κ : Type} {r : ℕ}
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (locals : List (Output × Sub r → κ)) :
    (runMerges bank locals).size = bank.size +
      locals.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) := by
  induction locals generalizing bank with
  | nil => simp [runMerges]
  | cons selector rest ih =>
      rw [runMerges, ih, mergeStep_size]
      simp only [List.length_cons, Nat.succ_mul]
      omega

noncomputable def runStates {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) (state : State r A T) :
    List (State r A T) → State r A T
  | [] => state
  | next :: rest => runStates ctx (merge ctx state next) rest

/-- Reusing the same growing DAG preserves all local input wires and computes
the exact sequence of polynomial repair states. Local-table construction is
accounted for in the supplied initial bank, not hidden in the merge bound. -/
theorem runMerges_state {α κ A T : Type} [CommRing A] [CommRing T] {r : ℕ}
    (hchar : ∀ x : A, x + x = 0) (ctx : RepairContext A T)
    (ρ : α → A)
    (entries : List ((Output × Sub r → κ) × State r A T))
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (old : State r A T)
    (hold : ∀ x, bank.value (Nat.castRingHom A) ρ (Sum.inr x) = stateOutput ctx old x)
    (hentries : ∀ entry ∈ entries, ∀ x,
      bank.value (Nat.castRingHom A) ρ (Sum.inl (entry.1 x)) = stateOutput ctx entry.2 x)
    (x : Output × Sub r) :
    (runMerges bank (entries.map Prod.fst)).value (Nat.castRingHom A) ρ (Sum.inr x) =
      stateOutput ctx (runStates ctx old (entries.map Prod.snd)) x := by
  induction entries generalizing bank old with
  | nil => exact hold x
  | cons entry rest ih =>
      rcases entry with ⟨selector, next⟩
      simp only [List.map_cons, runMerges, runStates]
      apply ih (mergeStep bank selector) (merge ctx old next)
      · intro y
        apply mergeStep_state hchar ctx bank selector ρ old next hold
        intro z
        exact hentries (selector, next) (by simp) z
      · intro entry hmem z
        rw [mergeStep_external]
        exact hentries entry (by simp [hmem]) z

end P06IteratedMergeCircuit

namespace P06FieldBlockMerge

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair MvPolynomial

noncomputable section

variable (K : Type) [Field K] [CharP K 2]

theorem fieldInitial_valid (r n : ℕ) : (fieldInitial K r n).Valid (fieldContext K n) := by
  intro s
  constructor
  · simp [fieldInitial, fieldContext]
  constructor
  · change (0 : FieldTarget K n) =
      (if s = ∅ then 1 else 0) + (if s = ∅ then 1 else 0)
    exact (field_target_add_self K n _).symm
  · exact fieldSlotLinear_zero K

def fieldLocal {r n : ℕ} (raw : Subsets r → FieldTarget K n) :
    State r (FieldSource K n) (FieldTarget K n) where
  raw := raw
  reduced s := fieldSquarefree K (raw s)
  repair s := fieldRepair K (raw s)

theorem fieldLocal_valid {r n : ℕ} (raw : Subsets r → FieldTarget K n) :
    (fieldLocal K raw).Valid (fieldContext K n) := by
  intro s
  exact ⟨fieldRepair_zero K (raw s), fieldRepair_generator K (raw s),
    fieldRepair_slotLinear K (raw s)⟩

def fieldRunBlocks {r n : ℕ} (state : State r (FieldSource K n) (FieldTarget K n)) :
    List (Subsets r → FieldTarget K n) → State r (FieldSource K n) (FieldTarget K n)
  | [] => state
  | block :: rest => fieldRunBlocks (merge (fieldContext K n) state (fieldLocal K block)) rest

theorem fieldRunBlocks_valid {r n : ℕ} (state : State r (FieldSource K n) (FieldTarget K n))
    (blocks : List (Subsets r → FieldTarget K n)) (h : state.Valid (fieldContext K n)) :
    (fieldRunBlocks K state blocks).Valid (fieldContext K n) := by
  induction blocks generalizing state with
  | nil => exact h
  | cons block rest ih =>
      exact ih _ (merge_valid (fieldContext K n) h (fieldLocal_valid K block))

end
end P06FieldBlockMerge

namespace P06FieldBlockDegree

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair
  P06FieldBlockMerge MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

def DegreeBound {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n)) (d : ℕ) : Prop :=
  ∀ s, (state.raw s).totalDegree ≤ s.card * d ∧
    (state.reduced s).totalDegree ≤ s.card * d ∧
    (state.repair s).totalDegree ≤ s.card * d

private theorem split_budget {r : ℕ} {s u : Subsets r} (hu : u ∈ s.powerset) (d : ℕ) :
    u.card * d + (s \ u).card * d = s.card * d := by
  have hsub : u ⊆ s := Finset.mem_powerset.mp hu
  rw [← Nat.add_mul]
  congr 1
  have h := Finset.card_sdiff_add_card_eq_card hsub
  omega

private theorem lifted_degree {n : ℕ} (p : FieldTarget K n) :
    (fieldLift K p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le Sum.inl p

theorem field_merge_degreeBound {r n : ℕ}
    {old localState : State r (FieldSource K n) (FieldTarget K n)}
    {d : ℕ} (hold : DegreeBound K old d) (hlocal : DegreeBound K localState d) :
    DegreeBound K (merge (fieldContext K n) old localState) d := by
  intro s
  constructor
  · change (∑ u ∈ s.powerset, old.raw u * localState.raw (s \ u)).totalDegree ≤ s.card * d
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u hu
    calc
      (old.raw u * localState.raw (s \ u)).totalDegree ≤
          (old.raw u).totalDegree + (localState.raw (s \ u)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ u.card * d + (s \ u).card * d :=
        Nat.add_le_add (hold u).1 (hlocal (s \ u)).1
      _ = s.card * d := split_budget hu d
  constructor
  · change (∑ u ∈ s.powerset, old.reduced u * localState.reduced (s \ u)).totalDegree ≤ s.card * d
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u hu
    calc
      (old.reduced u * localState.reduced (s \ u)).totalDegree ≤
          (old.reduced u).totalDegree + (localState.reduced (s \ u)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ u.card * d + (s \ u).card * d :=
        Nat.add_le_add (hold u).2.1 (hlocal (s \ u)).2.1
      _ = s.card * d := split_budget hu d
  · change (∑ u ∈ s.powerset,
      (old.repair u * fieldLift K (localState.raw (s \ u)) +
        fieldLift K (old.reduced u) * localState.repair (s \ u))).totalDegree ≤ s.card * d
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u hu
    apply le_trans (MvPolynomial.totalDegree_add _ _)
    apply max_le
    · calc
        (old.repair u * fieldLift K (localState.raw (s \ u))).totalDegree ≤
            (old.repair u).totalDegree + (fieldLift K (localState.raw (s \ u))).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ u.card * d + (s \ u).card * d := Nat.add_le_add (hold u).2.2
          ((lifted_degree K _).trans (hlocal (s \ u)).1)
        _ = s.card * d := split_budget hu d
    · calc
        (fieldLift K (old.reduced u) * localState.repair (s \ u)).totalDegree ≤
            (fieldLift K (old.reduced u)).totalDegree + (localState.repair (s \ u)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ u.card * d + (s \ u).card * d := Nat.add_le_add
          ((lifted_degree K _).trans (hold u).2.1) (hlocal (s \ u)).2.2
        _ = s.card * d := split_budget hu d

theorem fieldSquarefree_degree {n : ℕ} (p : FieldTarget K n) :
    (fieldSquarefree K p).totalDegree ≤ p.totalDegree := by
  classical
  unfold fieldSquarefree
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  have huniv : exponentListSum e monomialCoordinateList = e.sum (fun _ v => v) := by
    calc
      exponentListSum e monomialCoordinateList =
          Finset.univ.sum (fun i : Fin n => e i) := by
            simp [exponentListSum, monomialCoordinateList, Finset.sum_map_toList]
      _ = e.sum (fun _ v => v) := by
        symm
        exact Finsupp.sum_fintype e (fun _ v => v) (by intro i; rfl)
  have hedeg : exponentListSum e monomialCoordinateList ≤ p.totalDegree := by
    rw [huniv]
    change e.sum (fun _ v => v) ≤
      p.support.sup (fun t => t.sum fun _ v => v)
    exact Finset.le_sup (α := ℕ) (s := p.support)
      (f := fun t : Fin n →₀ ℕ => t.sum fun _ v => v) he
  have hred := coordinateReductionProduct_totalDegree_le e monomialCoordinateList
  have hmap : (fieldMonomialReduced K e).totalDegree ≤ (squarefreeMonomial e).totalDegree :=
    totalDegree_map_le (baseMap K) _
  have hmul := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (MvPolynomial.coeff e p)) (fieldMonomialReduced K e)
  have hterm : (MvPolynomial.C (MvPolynomial.coeff e p) *
      fieldMonomialReduced K e).totalDegree ≤ (fieldMonomialReduced K e).totalDegree := by
    simpa using hmul
  exact hterm.trans (hmap.trans (by simpa [squarefreeMonomial] using hred.trans hedeg))

theorem fieldInitial_degreeBound (r n d : ℕ) : DegreeBound K (fieldInitial K r n) d := by
  intro s
  by_cases hs : s = ∅ <;> simp [fieldInitial, hs]

theorem fieldLocal_degreeBound {r n d : ℕ} (raw : Subsets r → FieldTarget K n)
    (hraw : ∀ s, (raw s).totalDegree ≤ s.card * d) :
    DegreeBound K (fieldLocal K raw) d := by
  intro s
  refine ⟨hraw s, (fieldSquarefree_degree K _).trans (hraw s), ?_⟩
  exact (fieldRepair_totalDegree K _).trans ((Nat.sub_le _ _).trans (hraw s))

theorem fieldRunBlocks_degreeBound {r n d : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (blocks : List (Subsets r → FieldTarget K n))
    (hstate : DegreeBound K state d)
    (hblocks : ∀ block ∈ blocks, ∀ s, (block s).totalDegree ≤ s.card * d) :
    DegreeBound K (fieldRunBlocks K state blocks) d := by
  induction blocks generalizing state with
  | nil => exact hstate
  | cons block rest ih =>
      apply ih
      · exact field_merge_degreeBound K hstate (fieldLocal_degreeBound K block
          (fun s => hblocks block (by simp) s))
      · intro b hb
        exact hblocks b (by simp [hb])

theorem field_blocks_degree {r n d : ℕ}
    (blocks : List (Subsets r → FieldTarget K n))
    (hblocks : ∀ block ∈ blocks, ∀ s, (block s).totalDegree ≤ s.card * d) :
    ((fieldRunBlocks K (fieldInitial K r n) blocks).repair
      (Finset.univ : Subsets r)).totalDegree ≤ r * d := by
  have h := fieldRunBlocks_degreeBound K (fieldInitial K r n) blocks
    (fieldInitial_degreeBound K r n d) hblocks (Finset.univ : Subsets r)
  simpa using h.2.2

end
end P06FieldBlockDegree

namespace P06SubfieldNorm

open MvPolynomial

private theorem coordinateReductionFactor_degreeOf {n : ℕ}
    (e : Fin n →₀ ℕ) (i j : Fin n) :
    ((monomialCoordinateData e j).reduction).degreeOf i ≤
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases he : e i = 0 <;> simp [monomialCoordinateData, he]
  · by_cases he : e j = 0 <;>
      simp [monomialCoordinateData, he, hij, degreeOf_X_of_ne]

private theorem coordinateReductionProduct_degreeOf_eq_zero_of_not_mem
    {n : ℕ} (e : Fin n →₀ ℕ) (is : List (Fin n)) (i : Fin n)
    (hi : i ∉ is) :
    (coordinateReductionProduct e is).degreeOf i = 0 := by
  induction is with
  | nil => simp [coordinateReductionProduct]
  | cons j js ih =>
      have hij : i ≠ j := by
        intro h
        apply hi
        simp [h]
      have htail : i ∉ js := by
        intro h
        apply hi
        simp [h]
      have hf := coordinateReductionFactor_degreeOf e i j
      have hprod := MvPolynomial.degreeOf_mul_le i
        ((monomialCoordinateData e j).reduction)
        (coordinateReductionProduct e js)
      simp only [coordinateReductionProduct] at hprod ⊢
      have hfactor : ((monomialCoordinateData e j).reduction).degreeOf i = 0 := by
        have := hf
        simp [hij] at this
        omega
      rw [hfactor, ih htail] at hprod
      omega

private theorem coordinateReductionProduct_degreeOf_le_one
    {n : ℕ} (e : Fin n →₀ ℕ) (is : List (Fin n))
    (hnodup : is.Nodup) (i : Fin n) :
    (coordinateReductionProduct e is).degreeOf i ≤ 1 := by
  induction is with
  | nil => simp [coordinateReductionProduct]
  | cons j js ih =>
      simp only [List.nodup_cons] at hnodup
      have hmul := MvPolynomial.degreeOf_mul_le i
        ((monomialCoordinateData e j).reduction)
        (coordinateReductionProduct e js)
      simp only [coordinateReductionProduct] at hmul ⊢
      by_cases hij : i = j
      · subst j
        have htail : (coordinateReductionProduct e js).degreeOf i = 0 :=
          coordinateReductionProduct_degreeOf_eq_zero_of_not_mem e js i hnodup.1
        have hhead : ((monomialCoordinateData e i).reduction).degreeOf i ≤ 1 := by
          by_cases he : e i = 0 <;> simp [monomialCoordinateData, he]
        rw [htail] at hmul
        omega
      · have hhead : ((monomialCoordinateData e j).reduction).degreeOf i = 0 := by
          by_cases he : e j = 0
          · simp [monomialCoordinateData, he]
          · simp [monomialCoordinateData, he, hij, degreeOf_X_of_ne]
        have htail : (coordinateReductionProduct e js).degreeOf i ≤ 1 :=
          ih hnodup.2
        have hmul' :
            (coordinateReductionProduct e (j :: js)).degreeOf i ≤
              (coordinateReductionProduct e js).degreeOf i := by
          simpa [coordinateReductionProduct, hhead] using hmul
        exact hmul'.trans htail

private theorem squarefreeMonomial_degreeOf_le_one {n : ℕ}
    (e : Fin n →₀ ℕ) (i : Fin n) :
    (squarefreeMonomial e).degreeOf i ≤ 1 := by
  unfold squarefreeMonomial
  exact coordinateReductionProduct_degreeOf_le_one e monomialCoordinateList
    (by simpa [monomialCoordinateList] using Finset.nodup_toList (Finset.univ : Finset (Fin n))) i

theorem squarefreePart_multilinear {n : ℕ} (p : TargetPoly n) :
    ∀ i : Fin n, (squarefreePart p).degreeOf i ≤ 1 := by
  classical
  intro i
  unfold squarefreePart
  calc
    (∑ e ∈ p.support,
      MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e).degreeOf i ≤
        p.support.sup (fun e =>
          (MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e).degreeOf i) :=
      degreeOf_sum_le i p.support
        (fun e => MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e)
    _ ≤ 1 := by
      apply Finset.sup_le
      intro e he
      have hmul := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (MvPolynomial.coeff e p)) (squarefreeMonomial e)
      have hC : (MvPolynomial.C (MvPolynomial.coeff e p) : TargetPoly n).degreeOf i = 0 := by
        simp
      have hsquare := squarefreeMonomial_degreeOf_le_one e i
      omega

/-- Variables outside a finite set occur with exponent zero. -/
def UsesOnly {n : ℕ} (p : TargetPoly n) (vars : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ vars → p.degreeOf i = 0

private theorem coordinateReductionProduct_degreeOf_zero_of_exp_zero
    {n : ℕ} (e : Fin n →₀ ℕ) (is : List (Fin n)) (i : Fin n)
    (he : e i = 0) :
    (coordinateReductionProduct e is).degreeOf i = 0 := by
  induction is with
  | nil => simp [coordinateReductionProduct]
  | cons j js ih =>
      have hhead : ((monomialCoordinateData e j).reduction).degreeOf i = 0 := by
        by_cases hij : i = j
        · subst j
          simp [monomialCoordinateData, he]
        · by_cases hj : e j = 0 <;>
            simp [monomialCoordinateData, hj, hij, degreeOf_X_of_ne]
      have htail := ih
      have hmul := MvPolynomial.degreeOf_mul_le i
        ((monomialCoordinateData e j).reduction)
        (coordinateReductionProduct e js)
      simp only [coordinateReductionProduct] at hmul ⊢
      rw [hhead, htail] at hmul
      omega

private theorem squarefreeMonomial_degreeOf_zero_of_exp_zero {n : ℕ}
    (e : Fin n →₀ ℕ) (i : Fin n) (he : e i = 0) :
    (squarefreeMonomial e).degreeOf i = 0 := by
  unfold squarefreeMonomial
  exact coordinateReductionProduct_degreeOf_zero_of_exp_zero
    e monomialCoordinateList i he

theorem squarefreePart_usesOnly {n : ℕ} (p : TargetPoly n)
    (vars : Finset (Fin n)) (hp : UsesOnly p vars) :
    UsesOnly (squarefreePart p) vars := by
  classical
  intro i hi
  unfold squarefreePart
  apply Nat.eq_zero_of_le_zero
  calc
    (∑ e ∈ p.support,
      MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e).degreeOf i ≤
        p.support.sup (fun e =>
          (MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e).degreeOf i) :=
      degreeOf_sum_le i p.support
        (fun e => MvPolynomial.C (MvPolynomial.coeff e p) * squarefreeMonomial e)
    _ ≤ 0 := by
      apply Finset.sup_le
      intro e he
      have hexp : e i = 0 := by
        have h := MvPolynomial.monomial_le_degreeOf i he
        rw [hp i hi] at h
        omega
      have hC : (MvPolynomial.C (MvPolynomial.coeff e p) : TargetPoly n).degreeOf i = 0 := by
        simp
      have hmono := squarefreeMonomial_degreeOf_zero_of_exp_zero e i hexp
      have hmul := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (MvPolynomial.coeff e p)) (squarefreeMonomial e)
      omega

end P06SubfieldNorm

namespace P06FieldSquarefree

open P06SubfieldNorm P06FieldSlotRepair MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

private theorem squarefree_monomial_as_part {n : ℕ} (e : Fin n →₀ ℕ) :
    squarefreePart (MvPolynomial.monomial e (1 : ZMod 2)) = squarefreeMonomial e := by
  classical
  simp [squarefreePart, MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

private theorem degreeOf_map_le {ι : Type*} [DecidableEq ι]
    {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial ι R) (i : ι) :
    (MvPolynomial.map f p).degreeOf i ≤ p.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

theorem fieldSquarefree_multilinear {n : ℕ} (p : FieldTarget K n) :
    ∀ i : Fin n, (fieldSquarefree K p).degreeOf i ≤ 1 := by
  classical
  intro i
  unfold fieldSquarefree
  calc
    (∑ e ∈ p.support,
      MvPolynomial.C (MvPolynomial.coeff e p) * fieldMonomialReduced K e).degreeOf i ≤
        p.support.sup (fun e =>
          (MvPolynomial.C (MvPolynomial.coeff e p) * fieldMonomialReduced K e).degreeOf i) :=
      degreeOf_sum_le i p.support _
    _ ≤ 1 := by
      apply Finset.sup_le
      intro e he
      have hmul := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (MvPolynomial.coeff e p)) (fieldMonomialReduced K e)
      have hC : (MvPolynomial.C (MvPolynomial.coeff e p) : FieldTarget K n).degreeOf i = 0 := by simp
      have hmap : (fieldMonomialReduced K e).degreeOf i ≤ (squarefreeMonomial e).degreeOf i :=
        degreeOf_map_le (baseMap K) _ i
      have hsquare : (squarefreeMonomial e).degreeOf i ≤ 1 := by
        rw [← squarefree_monomial_as_part e]
        exact squarefreePart_multilinear _ i
      omega

def FieldUsesOnly {n : ℕ} (p : FieldTarget K n) (vars : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ vars → p.degreeOf i = 0

theorem fieldSquarefree_usesOnly {n : ℕ} (p : FieldTarget K n)
    (vars : Finset (Fin n)) (hp : FieldUsesOnly K p vars) :
    FieldUsesOnly K (fieldSquarefree K p) vars := by
  classical
  intro i hi
  unfold fieldSquarefree
  apply Nat.eq_zero_of_le_zero
  calc
    (∑ e ∈ p.support,
      MvPolynomial.C (MvPolynomial.coeff e p) * fieldMonomialReduced K e).degreeOf i ≤
        p.support.sup (fun e =>
          (MvPolynomial.C (MvPolynomial.coeff e p) * fieldMonomialReduced K e).degreeOf i) :=
      degreeOf_sum_le i p.support _
    _ ≤ 0 := by
      apply Finset.sup_le
      intro e he
      have hexp : e i = 0 := by
        have h := MvPolynomial.monomial_le_degreeOf i he
        rw [hp i hi] at h
        omega
      have hC : (MvPolynomial.C (MvPolynomial.coeff e p) : FieldTarget K n).degreeOf i = 0 := by simp
      have hf2 : (squarefreeMonomial e).degreeOf i = 0 := by
        rw [← squarefree_monomial_as_part e]
        apply squarefreePart_usesOnly _ vars _ i hi
        intro j hj
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_monomial]
        simp only [one_ne_zero, ↓reduceIte, Finset.sup_singleton]
        have hbound := MvPolynomial.monomial_le_degreeOf j he
        rw [hp j hj] at hbound
        omega
      have hmap := degreeOf_map_le (baseMap K) (squarefreeMonomial e) i
      have hmul := MvPolynomial.degreeOf_mul_le i
        (MvPolynomial.C (MvPolynomial.coeff e p)) (fieldMonomialReduced K e)
      change (fieldMonomialReduced K e).degreeOf i ≤ _ at hmap
      omega

end
end P06FieldSquarefree

namespace P06FieldDisjointBlocks

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair
  P06FieldBlockMerge P06FieldBlockDegree P06FieldSquarefree MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

def FieldMultilinear {n : ℕ} (p : FieldTarget K n) : Prop :=
  ∀ i : Fin n, p.degreeOf i ≤ 1

theorem field_multilinear_eq_one {n : ℕ} (p : FieldTarget K n)
    (hdegree : FieldMultilinear K p)
    (heval : ∀ a : Fin n → K, (∀ i, a i = 0 ∨ a i = 1) → MvPolynomial.aeval a p = 1) :
    p = 1 := by
  classical
  let q : FieldTarget K n := p - 1
  have hqdegree : ∀ i : Fin n, q.degreeOf i ≤ 1 := by
    intro i
    exact (degreeOf_sub_le i p 1).trans (max_le (hdegree i) (by simp))
  have hqzero : q = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset q (fun _ : Fin n => ({0, 1} : Finset K))
    · intro i
      simpa using hqdegree i
    · intro a ha
      have ha' : ∀ i, a i = 0 ∨ a i = 1 := by
        intro i
        simpa using ha i
      have heval' : MvPolynomial.eval a p = 1 := by
        simpa only [MvPolynomial.aeval_eq_eval] using heval a ha'
      dsimp [q]
      simp [heval']
  exact sub_eq_zero.mp hqzero

private theorem mul_multilinear_disjoint {n : ℕ} (p q : FieldTarget K n)
    (B C : Finset (Fin n)) (hp : FieldMultilinear K p) (hq : FieldMultilinear K q)
    (hpSupport : FieldUsesOnly K p B) (hqSupport : FieldUsesOnly K q C)
    (hBC : Disjoint B C) : FieldMultilinear K (p * q) := by
  intro i
  have hmul := MvPolynomial.degreeOf_mul_le i p q
  by_cases hi : i ∈ B
  · have hz := hqSupport i ((Finset.disjoint_left.mp hBC) hi)
    rw [hz] at hmul
    exact hmul.trans (by simpa [hz] using hp i)
  · have hz := hpSupport i hi
    rw [hz] at hmul
    exact hmul.trans (by simpa [hz] using hq i)

private theorem sum_multilinear {n : ℕ} {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → FieldTarget K n)
    (h : ∀ i ∈ s, FieldMultilinear K (f i)) :
    FieldMultilinear K (∑ i ∈ s, f i) := by
  classical
  intro i
  calc
    (∑ j ∈ s, f j).degreeOf i ≤ s.sup (fun j => (f j).degreeOf i) :=
      degreeOf_sum_le i s f
    _ ≤ 1 := by
      apply Finset.sup_le
      intro j hj
      exact h j hj i

structure FieldSupportedBlock (r n : ℕ) where
  raw : Subsets r → FieldTarget K n
  vars : Finset (Fin n)
  uses : ∀ s, FieldUsesOnly K (raw s) vars

def blockUnion {r n : ℕ} : List (FieldSupportedBlock K r n) → Finset (Fin n)
  | [] => ∅
  | b :: rest => b.vars ∪ blockUnion rest

def PairwiseDisjoint {r n : ℕ} : List (FieldSupportedBlock K r n) → Prop
  | [] => True
  | b :: rest => (∀ c ∈ rest, Disjoint b.vars c.vars) ∧ PairwiseDisjoint rest

private theorem uses_mul {n : ℕ} (p q : FieldTarget K n)
    (B C : Finset (Fin n)) (hp : FieldUsesOnly K p B) (hq : FieldUsesOnly K q C) :
    FieldUsesOnly K (p * q) (B ∪ C) := by
  intro i hi
  have hpzero : p.degreeOf i = 0 := hp i (by
    intro h
    exact hi (Finset.mem_union.mpr (Or.inl h)))
  have hqzero : q.degreeOf i = 0 := hq i (by
    intro h
    exact hi (Finset.mem_union.mpr (Or.inr h)))
  have hm := MvPolynomial.degreeOf_mul_le i p q
  rw [hpzero, hqzero] at hm
  exact Nat.eq_zero_of_le_zero (by omega)

private theorem uses_sum {n : ℕ} {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → FieldTarget K n) (vars : Finset (Fin n))
    (h : ∀ i ∈ s, FieldUsesOnly K (f i) vars) :
    FieldUsesOnly K (∑ i ∈ s, f i) vars := by
  classical
  intro j hj
  apply Nat.eq_zero_of_le_zero
  calc
    (∑ i ∈ s, f i).degreeOf j ≤ s.sup (fun i => (f i).degreeOf j) :=
      degreeOf_sum_le j s f
    _ ≤ 0 := by
      apply Finset.sup_le
      intro i hi
      exact le_of_eq (h i hi j hj)

theorem field_merge_reduced_supported {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (block : FieldSupportedBlock K r n) (oldVars : Finset (Fin n))
    (hstate : ∀ s, FieldMultilinear K (state.reduced s) ∧
      FieldUsesOnly K (state.reduced s) oldVars)
    (hdisj : Disjoint oldVars block.vars) :
    ∀ s, FieldMultilinear K
      ((merge (fieldContext K n) state (fieldLocal K block.raw)).reduced s) ∧
      FieldUsesOnly K ((merge (fieldContext K n) state (fieldLocal K block.raw)).reduced s)
        (oldVars ∪ block.vars) := by
  intro s
  let term : Subsets r → FieldTarget K n :=
    fun u => state.reduced u * fieldSquarefree K (block.raw (s \ u))
  constructor
  · change FieldMultilinear K (∑ u ∈ s.powerset, term u)
    apply sum_multilinear K s.powerset term
    intro u hu
    exact mul_multilinear_disjoint K _ _ oldVars block.vars (hstate u).1
      (fieldSquarefree_multilinear K _) (hstate u).2
      (fieldSquarefree_usesOnly K _ _ (block.uses _)) hdisj
  · change FieldUsesOnly K (∑ u ∈ s.powerset, term u) (oldVars ∪ block.vars)
    apply uses_sum K
    intro u hu
    exact uses_mul K _ _ oldVars block.vars (hstate u).2
      (fieldSquarefree_usesOnly K _ _ (block.uses _))

theorem field_initial_supported {r n : ℕ} :
    ∀ s, FieldMultilinear K ((fieldInitial K r n).reduced s) ∧
      FieldUsesOnly K ((fieldInitial K r n).reduced s) ∅ := by
  intro s
  by_cases hs : s = ∅ <;> simp [fieldInitial, FieldMultilinear, FieldUsesOnly, hs]

theorem field_runBlocks_reduced_supported {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (blocks : List (FieldSupportedBlock K r n)) (oldVars : Finset (Fin n))
    (hstate : ∀ s, FieldMultilinear K (state.reduced s) ∧ FieldUsesOnly K (state.reduced s) oldVars)
    (hpair : PairwiseDisjoint K blocks)
    (hold : ∀ b ∈ blocks, Disjoint oldVars b.vars) :
    ∀ s, FieldMultilinear K
      ((fieldRunBlocks K state (blocks.map FieldSupportedBlock.raw)).reduced s) ∧
      FieldUsesOnly K ((fieldRunBlocks K state (blocks.map FieldSupportedBlock.raw)).reduced s)
        (oldVars ∪ blockUnion K blocks) := by
  induction blocks generalizing state oldVars with
  | nil =>
      intro s
      simpa [fieldRunBlocks, blockUnion] using hstate s
  | cons b rest ih =>
      rcases hpair with ⟨hhead, htail⟩
      have hmerged := field_merge_reduced_supported K state b oldVars hstate
        (hold b (by simp))
      have hhold : ∀ c ∈ rest, Disjoint (oldVars ∪ b.vars) c.vars := by
        intro c hc
        apply Finset.disjoint_left.mpr
        intro i hi hci
        rcases Finset.mem_union.mp hi with hiOld | hiBlock
        · exact (Finset.disjoint_left.mp (hold c (by simp [hc]))) hiOld hci
        · exact (Finset.disjoint_left.mp (hhead c hc)) hiBlock hci
      simpa [fieldRunBlocks, blockUnion, List.map_cons, Finset.union_assoc] using
        ih (merge (fieldContext K n) state (fieldLocal K b.raw))
          (oldVars ∪ b.vars) hmerged htail hhold

theorem field_disjoint_reduced_multilinear {r n : ℕ}
    (blocks : List (FieldSupportedBlock K r n)) (hpair : PairwiseDisjoint K blocks) :
    FieldMultilinear K
      ((fieldRunBlocks K (fieldInitial K r n) (blocks.map FieldSupportedBlock.raw)).reduced
        (Finset.univ : Subsets r)) := by
  have h := field_runBlocks_reduced_supported K (fieldInitial K r n) blocks ∅
    (field_initial_supported K) hpair (by intro b hb; simp)
  exact (h (Finset.univ : Subsets r)).1

end
end P06FieldDisjointBlocks

namespace P06FieldBlockOutput

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair
  P06FieldBlockMerge P06FieldBlockDegree P06FieldSquarefree P06FieldDisjointBlocks MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

private theorem char_two_add_self (x : K) : x + x = 0 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    x + x = (2 : K) * x := by ring
    _ = 0 := by rw [htwo]; simp

theorem field_boolean_evals_equal {n : ℕ} (ρ : Fin n → K)
    (hρ : ∀ i, ρ i = 0 ∨ ρ i = 1) (p : FieldSource K n) :
    MvPolynomial.aeval ρ (fieldGeneratorEval K n p) =
      MvPolynomial.aeval ρ (fieldZeroEval K n p) := by
  change MvPolynomial.aeval ρ (MvPolynomial.aeval (fieldGeneratorMap K n) p) =
    MvPolynomial.aeval ρ (MvPolynomial.aeval (fieldZeroMap K n) p)
  rw [MvPolynomial.aeval_eq_bind₁ (fieldGeneratorMap K n),
    MvPolynomial.aeval_eq_bind₁ (fieldZeroMap K n)]
  rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁]
  have hmap :
      (fun i : SlotVars n => MvPolynomial.aeval ρ (fieldGeneratorMap K n i)) =
      (fun i : SlotVars n => MvPolynomial.aeval ρ (fieldZeroMap K n i)) := by
    funext i
    cases i with
    | inl i => simp [fieldGeneratorMap, fieldZeroMap]
    | inr i =>
        simp only [fieldGeneratorMap, fieldZeroMap, Sum.elim_inr, map_add,
          map_pow, MvPolynomial.aeval_X, map_zero]
        rcases hρ i with h | h <;> rw [h] <;> simp [char_two_add_self K]
  rw [hmap]

theorem field_valid_evaluations_equal {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (hvalid : state.Valid (fieldContext K n))
    (s : Subsets r) (ρ : Fin n → K) (hρ : ∀ i, ρ i = 0 ∨ ρ i = 1) :
    MvPolynomial.aeval ρ (state.raw s) = MvPolynomial.aeval ρ (state.reduced s) := by
  have hz := (hvalid s).1
  have hb := (hvalid s).2.1
  have heq := field_boolean_evals_equal K ρ hρ (state.repair s)
  change fieldZeroEval K n (state.repair s) = 0 at hz
  change fieldGeneratorEval K n (state.repair s) = state.raw s + state.reduced s at hb
  rw [hb, hz] at heq
  simp only [map_add, map_zero] at heq
  symm
  calc
    MvPolynomial.aeval ρ (state.reduced s) =
        MvPolynomial.aeval ρ (state.reduced s) +
          (MvPolynomial.aeval ρ (state.raw s) + MvPolynomial.aeval ρ (state.raw s)) := by
      rw [char_two_add_self K]; simp
    _ = (MvPolynomial.aeval ρ (state.raw s) + MvPolynomial.aeval ρ (state.reduced s)) +
        MvPolynomial.aeval ρ (state.raw s) := by ring
    _ = MvPolynomial.aeval ρ (state.raw s) := by rw [heq]; simp

/-- Actual field-valued slot repair for disjoint supported blocks. The raw
output's Boolean value is an explicit input condition, not inferred from the DAG. -/
theorem field_disjoint_block_certificate {r n d : ℕ}
    (blocks : List (FieldSupportedBlock K r n)) (hpair : PairwiseDisjoint K blocks)
    (hdegree : ∀ b ∈ blocks, ∀ s, (b.raw s).totalDegree ≤ s.card * d)
    (hraw : ∀ ρ : Fin n → K, (∀ i, ρ i = 0 ∨ ρ i = 1) →
      MvPolynomial.aeval ρ
        ((fieldRunBlocks K (fieldInitial K r n) (blocks.map FieldSupportedBlock.raw)).raw
          (Finset.univ : Subsets r)) = 1) :
    let state := fieldRunBlocks K (fieldInitial K r n) (blocks.map FieldSupportedBlock.raw)
    let s : Subsets r := Finset.univ
    fieldZeroEval K n (state.repair s) = 0 ∧
      fieldGeneratorEval K n (state.repair s) = 1 + state.raw s ∧
      FieldSlotLinear K (state.repair s) ∧ (state.repair s).totalDegree ≤ r * d := by
  let state := fieldRunBlocks K (fieldInitial K r n) (blocks.map FieldSupportedBlock.raw)
  let s : Subsets r := Finset.univ
  have hv : state.Valid (fieldContext K n) :=
    fieldRunBlocks_valid K (fieldInitial K r n) _ (fieldInitial_valid K r n)
  have hred : state.reduced s = 1 := by
    apply field_multilinear_eq_one K _ (field_disjoint_reduced_multilinear K blocks hpair)
    intro ρ hρ
    rw [← field_valid_evaluations_equal K state hv s ρ hρ]
    exact hraw ρ hρ
  have hdegree' : ∀ block ∈ blocks.map FieldSupportedBlock.raw, ∀ s,
      (block s).totalDegree ≤ s.card * d := by
    intro block hblock s
    obtain ⟨b, hmem, heq⟩ := List.mem_map.mp hblock
    cases heq
    exact hdegree b hmem s
  refine ⟨(hv s).1, ?_, (hv s).2.2, field_blocks_degree K _ hdegree'⟩
  change fieldGeneratorEval K n (state.repair s) = 1 + state.raw s
  have hb : fieldGeneratorEval K n (state.repair s) = state.raw s + state.reduced s :=
    (hv s).2.1
  rw [hb, hred, add_comm]

end
end P06FieldBlockOutput

namespace P06FieldNormExpansion

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair
  P06FieldBlockMerge P06FieldBlockDegree P06FieldDisjointBlocks MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

def factorSum {r n : ℕ} (fs : List (Fin r → FieldTarget K n)) (j : Fin r) : FieldTarget K n :=
  (fs.map fun f => f j).sum

theorem merge_raw_factor {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (a f : Fin r → FieldTarget K n)
    (ha : ∀ s, state.raw s = ∏ j ∈ s, a j) :
    ∀ s, (merge (fieldContext K n) state (fieldLocal K (factorBlock K f))).raw s =
      ∏ j ∈ s, (a j + f j) := by
  intro s
  change (∑ u ∈ s.powerset, state.raw u * factorBlock K f (s \ u)) = _
  simp_rw [ha, factorBlock]
  exact (Finset.prod_add a f s).symm

theorem field_run_factors_raw {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (a : Fin r → FieldTarget K n) (fs : List (Fin r → FieldTarget K n))
    (ha : ∀ s, state.raw s = ∏ j ∈ s, a j) :
    ∀ s, (fieldRunBlocks K state (fs.map (factorBlock K))).raw s =
      ∏ j ∈ s, (a j + factorSum K fs j) := by
  induction fs generalizing state a with
  | nil =>
      intro s
      simpa [fieldRunBlocks, factorSum] using ha s
  | cons f rest ih =>
      intro s
      have hmerge := merge_raw_factor K state a f ha
      have h := ih (merge (fieldContext K n) state (fieldLocal K (factorBlock K f)))
        (fun j => a j + f j) hmerge s
      simpa [fieldRunBlocks, factorSum, List.map_cons, add_assoc] using h

theorem field_initial_raw {r n : ℕ} (s : Subsets r) :
    (fieldInitial K r n).raw s = ∏ _j ∈ s, (0 : FieldTarget K n) := by
  classical
  by_cases hs : s = ∅
  · simp [fieldInitial, hs]
  · have hnonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have hzero : (∏ _j ∈ s, (0 : FieldTarget K n)) = 0 := by
      obtain ⟨j, hj⟩ := hnonempty
      exact Finset.prod_eq_zero hj rfl
    simp [fieldInitial, hs, hzero]

theorem field_raw_factor_expansion {r n : ℕ}
    (fs : List (Fin r → FieldTarget K n)) (s : Subsets r) :
    (fieldRunBlocks K (fieldInitial K r n) (fs.map (factorBlock K))).raw s =
      ∏ j ∈ s, factorSum K fs j := by
  have h := field_run_factors_raw K (fieldInitial K r n) (fun _ => 0) fs
    (field_initial_raw K) s
  simpa using h

theorem factorSum_coefficientOrbit {r n : ℕ} (σ : K ≃+* K)
    (blocks : List (FieldTarget K n)) (j : Fin r) :
    factorSum K (blocks.map (coefficientOrbitBlock K σ)) j =
      coefficientMap (σ ^ j.val) blocks.sum := by
  simp only [factorSum, List.map_map, Function.comp_def, coefficientOrbitBlock, coefficientMap]
  let f : FieldTarget K n →+* FieldTarget K n := MvPolynomial.map (σ ^ j.val).toRingHom
  change (blocks.map fun p => f p).sum = f blocks.sum
  exact (map_list_sum f blocks).symm

theorem field_raw_coefficient_orbit {r n : ℕ} (σ : K ≃+* K)
    (blocks : List (FieldTarget K n)) (s : Subsets r) :
    (fieldRunBlocks K (fieldInitial K r n)
      ((blocks.map (coefficientOrbitBlock K σ)).map (factorBlock K))).raw s =
      ∏ j ∈ s, coefficientMap (σ ^ j.val) blocks.sum := by
  rw [field_raw_factor_expansion]
  apply Finset.prod_congr rfl
  intro j hj
  exact factorSum_coefficientOrbit K σ blocks j

end
end P06FieldNormExpansion

namespace P06FieldNormBlocks

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair
  P06FieldBlockMerge P06FieldBlockDegree P06FieldSquarefree P06FieldDisjointBlocks
  P06FieldNormExpansion MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

structure NormBlock (n : ℕ) where
  poly : FieldTarget K n
  vars : Finset (Fin n)
  uses : FieldUsesOnly K poly vars

private theorem degree_map_le {n : ℕ} (σ : K ≃+* K) (p : FieldTarget K n) (i : Fin n) :
    (coefficientMap σ p).degreeOf i ≤ p.degreeOf i := by
  rw [coefficientMap, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset σ.toRingHom p)

theorem orbit_block_uses {r n : ℕ} (σ : K ≃+* K) (b : NormBlock K n)
    (s : Subsets r) : FieldUsesOnly K (factorBlock K (coefficientOrbitBlock K σ b.poly) s) b.vars := by
  intro i hi
  apply Nat.eq_zero_of_le_zero
  calc
    (factorBlock K (coefficientOrbitBlock K σ b.poly) s).degreeOf i ≤
        ∑ j ∈ s, (coefficientOrbitBlock K σ b.poly j).degreeOf i := by
          exact MvPolynomial.degreeOf_prod_le i s _
    _ ≤ ∑ _j ∈ s, 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := degree_map_le K (σ ^ j.val) b.poly i
      change (coefficientOrbitBlock K σ b.poly j).degreeOf i ≤ _ at h
      rw [b.uses i hi] at h
      exact h
    _ = 0 := by simp

def supportedOrbitBlock {r n : ℕ} (σ : K ≃+* K) (b : NormBlock K n) :
    FieldSupportedBlock K r n where
  raw := factorBlock K (coefficientOrbitBlock K σ b.poly)
  vars := b.vars
  uses := orbit_block_uses K σ b

theorem orbit_block_degree {r n d : ℕ} (σ : K ≃+* K) (b : NormBlock K n)
    (hd : b.poly.totalDegree ≤ d) (s : Subsets r) :
    ((supportedOrbitBlock K σ b).raw s).totalDegree ≤ s.card * d := by
  change (∏ j ∈ s, coefficientMap (σ ^ j.val) b.poly).totalDegree ≤ s.card * d
  calc
    (∏ j ∈ s, coefficientMap (σ ^ j.val) b.poly).totalDegree ≤
        ∑ j ∈ s, (coefficientMap (σ ^ j.val) b.poly).totalDegree :=
      MvPolynomial.totalDegree_finsetProd s _
    _ ≤ ∑ _j ∈ s, d := by
      apply Finset.sum_le_sum
      intro j hj
      exact (totalDegree_map_le (σ ^ j.val).toRingHom b.poly).trans hd
    _ = s.card * d := by simp

end
end P06FieldNormBlocks

namespace P06SubfieldNorm

open MvPolynomial

noncomputable section

private def cycleSucc {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩

private def cyclePred {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  if hi : i.val = 0 then ⟨r - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

private def cycleSuccEquiv (r : ℕ) (hr : 0 < r) : Fin r ≃ Fin r where
  toFun := cycleSucc hr
  invFun := cyclePred hr
  left_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val + 1 < r
    · have hmod : (i.val + 1) % r = i.val + 1 := Nat.mod_eq_of_lt h
      have hpos : i.val + 1 ≠ 0 := by omega
      simp [cycleSucc, cyclePred, hmod, hpos]
    · have heq : i.val + 1 = r := by have hi := i.isLt; omega
      have hmod : (i.val + 1) % r = 0 := by rw [heq, Nat.mod_self]
      simp [cycleSucc, cyclePred, hmod, heq]
      omega
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val = 0
    · have hinv : cyclePred hr i = ⟨r - 1, by omega⟩ := by
        simp [cyclePred, h]
      rw [hinv]
      have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
      simp [cycleSucc, hr', Nat.mod_self, h]
    · have hpos : 0 < i.val := by omega
      have hlt : i.val - 1 + 1 < r := by have hi := i.isLt; omega
      have hmod : (i.val - 1 + 1) % r = i.val := by
        rw [Nat.sub_add_cancel hpos]
        exact Nat.mod_eq_of_lt i.isLt
      simp [cycleSucc, cyclePred, h, hpos, hmod]

private theorem coefficientMap_comp {R : Type*} {ι : Type*}
    [CommSemiring R] [DecidableEq ι] (σ : R ≃+* R)
    (P : MvPolynomial ι R) (i : ℕ) :
    coefficientMap σ (coefficientMap (σ ^ i) P) =
      coefficientMap (σ ^ (i + 1)) P := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_coefficientMap, coeff_coefficientMap]
  change σ ((σ ^ i) (MvPolynomial.coeff e P)) =
    (σ ^ (i + 1)) (MvPolynomial.coeff e P)
  rw [pow_succ']
  rfl

/-- A full coefficient-Frobenius orbit product is fixed as a polynomial when
its coefficient action has period `r`. -/
theorem coefficientOrbitNorm_fixed {R : Type*} {ι : Type*}
    [CommSemiring R] [DecidableEq ι] (σ : R ≃+* R)
    (P : MvPolynomial ι R) (r : ℕ) (hr : 0 < r)
    (hperiod : ∀ x : R, (σ ^ r) x = x) :
    coefficientMap σ (coefficientOrbitNorm σ P r) = coefficientOrbitNorm σ P r := by
  have hPfix : coefficientMap (σ ^ r) P = P :=
    (coefficientMap_eq_self_iff (σ ^ r) P).2 (fun e => hperiod _)
  have hmapid : coefficientMap (1 : R ≃+* R) P = P := by
    apply MvPolynomial.ext
    intro e
    simp [coeff_coefficientMap]
  have hstep (i : Fin r) :
      coefficientMap σ (coefficientMap (σ ^ i.val) P) =
        coefficientMap (σ ^ (cycleSucc hr i).val) P := by
    rw [coefficientMap_comp]
    by_cases h : i.val + 1 < r
    · have hval : (cycleSucc hr i).val = i.val + 1 := by
        simp [cycleSucc, Nat.mod_eq_of_lt h]
      rw [hval]
    · have heq : i.val + 1 = r := by have hi := i.isLt; omega
      have hi' : (cycleSucc hr i).val = 0 := by
        simp [cycleSucc, heq, Nat.mod_self]
      rw [heq, hi']
      rw [hPfix]
      exact hmapid.symm
  have hnormFin : coefficientOrbitNorm σ P r =
      ∏ i : Fin r, coefficientMap (σ ^ i.val) P := by
    unfold coefficientOrbitNorm
    symm
    calc
      (∏ i : Fin r, coefficientMap (σ ^ i.val) P) =
          ∏ i ∈ Finset.range r,
            (if h : i < r then coefficientMap (σ ^ (⟨i, h⟩ : Fin r).val) P else 1) :=
        Finset.prod_fin_eq_prod_range _
      _ = ∏ i ∈ Finset.range r, coefficientMap (σ ^ i) P := by
        apply Finset.prod_congr rfl
        intro i hi
        have hlt : i < r := Finset.mem_range.mp hi
        simp [hlt]
  rw [hnormFin]
  change MvPolynomial.map σ (∏ i : Fin r, coefficientMap (σ ^ i.val) P) =
    ∏ i : Fin r, coefficientMap (σ ^ i.val) P
  rw [map_prod]
  calc
    (∏ i : Fin r, coefficientMap σ (coefficientMap (σ ^ i.val) P)) =
        ∏ i : Fin r, coefficientMap (σ ^ (cycleSucc hr i).val) P := by
          apply Finset.prod_congr rfl
          intro i hi
          exact hstep i
    _ = ∏ i : Fin r, coefficientMap (σ ^ i.val) P := by
      exact Finset.prod_equiv (cycleSuccEquiv r hr) (by simp) (by intro i hi; rfl)

end
end P06SubfieldNorm

namespace P06FieldRepairEquivariance

open P06SubfieldNorm P06FieldSlotRepair MvPolynomial

noncomputable section

variable (K : Type*) [Field K] [CharP K 2]

private theorem fieldMonomialRepair_fixed {n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (e : Fin n →₀ ℕ) :
    coefficientMap σ (fieldMonomialRepair K e) = fieldMonomialRepair K e := by
  apply MvPolynomial.ext
  intro d
  rw [fieldMonomialRepair, mapSlot, coefficientMap, MvPolynomial.coeff_map]
  rw [MvPolynomial.coeff_map]
  exact hbase _

private theorem support_coefficientMap {n : ℕ} (σ : K ≃+* K)
    (p : FieldTarget K n) : (coefficientMap σ p).support = p.support := by
  ext e
  simp [MvPolynomial.mem_support_iff, coeff_coefficientMap]
private theorem fieldMonomialReduced_fixed {n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (e : Fin n →₀ ℕ) :
    coefficientMap σ (fieldMonomialReduced K e) = fieldMonomialReduced K e := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_coefficientMap, fieldMonomialReduced, mapTarget, MvPolynomial.coeff_map]
  exact hbase _

/-- Frobenius acts on the coefficients of the source repair, leaving each
base-field monomial repair unchanged. -/
theorem fieldRepair_coefficientMap {n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (p : FieldTarget K n) :
    coefficientMap σ (fieldRepair K p) = fieldRepair K (coefficientMap σ p) := by
  classical
  unfold fieldRepair
  rw [support_coefficientMap K σ p]
  rw [coefficientMap, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [map_mul, map_C]
  change MvPolynomial.C (σ (MvPolynomial.coeff e p)) *
      coefficientMap σ (fieldMonomialRepair K e) =
    MvPolynomial.C (MvPolynomial.coeff e (coefficientMap σ p)) *
      fieldMonomialRepair K e
  rw [fieldMonomialRepair_fixed K σ hbase, coeff_coefficientMap]

/-- The reduced target polynomial is equivariant under every coefficient
automorphism fixing the embedded prime field. -/
theorem fieldSquarefree_coefficientMap {n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (p : FieldTarget K n) :
    coefficientMap σ (fieldSquarefree K p) =
      fieldSquarefree K (coefficientMap σ p) := by
  classical
  unfold fieldSquarefree
  rw [support_coefficientMap K σ p]
  rw [coefficientMap, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [map_mul, map_C]
  change MvPolynomial.C (σ (MvPolynomial.coeff e p)) *
      coefficientMap σ (fieldMonomialReduced K e) =
    MvPolynomial.C (MvPolynomial.coeff e (coefficientMap σ p)) *
      fieldMonomialReduced K e
  rw [fieldMonomialReduced_fixed K σ hbase, coeff_coefficientMap]

end
end P06FieldRepairEquivariance

namespace P06FieldRepairEquivariance

open P06SubfieldNorm P06FieldSlotRepair P06FieldBlockMerge P06RankedConvolution

noncomputable section

variable {r : ℕ}

def relabelSet (τ : Fin r ≃ Fin r) (s : Subsets r) : Subsets r :=
  s.map τ.toEmbedding

theorem relabelSet_sdiff (τ : Fin r ≃ Fin r) (s a : Subsets r) :
    relabelSet τ (s \ a) = relabelSet τ s \ relabelSet τ a := by
  exact Finset.map_sdiff _ _

theorem sum_relabelSet (R : Type*) [AddCommMonoid R]
    (τ : Fin r ≃ Fin r) (s : Subsets r) (f : Subsets r → R) :
    (∑ a ∈ s.powerset, f (relabelSet τ.symm a)) =
      ∑ b ∈ (relabelSet τ.symm s).powerset, f b := by
  classical
  apply Finset.sum_bij (fun a _ => relabelSet τ.symm a)
  · intro a ha
    exact Finset.mem_powerset.mpr <| by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact Finset.mem_map.mpr ⟨y, Finset.mem_powerset.mp ha hy, rfl⟩
  · intro a ha b hb h
    have hinv := congrArg (relabelSet τ) h
    simpa [relabelSet] using hinv
  · intro b hb
    refine ⟨relabelSet τ b, ?_, ?_⟩
    · apply Finset.mem_powerset.mpr
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, hxy⟩
      have hy' := Finset.mem_powerset.mp hb hy
      rcases Finset.mem_map.mp hy' with ⟨z, hz, hzy⟩
      have hzxeq : z = x := by
        calc
          z = τ (τ.symm z) := by simp
          _ = τ y := congrArg τ hzy
          _ = x := hxy
      rw [← hzxeq]
      exact hz
    · ext x
      simp [relabelSet]
  · intro a ha
    rfl

end
end P06FieldRepairEquivariance

namespace P06BooleanRepair

open P06SubfieldNorm  MvPolynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem binary_nonzero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  have hval : x.val < 2 := ZMod.val_lt x
  have hnonzero : x.val ≠ 0 := by
    intro hz
    apply hx
    apply ZMod.val_injective 2
    simpa using hz
  apply ZMod.val_injective 2
  simp only [ZMod.val_one]
  omega

theorem geometricSeries_totalDegree {n : ℕ} (p : TargetPoly n) (e : ℕ) :
    (geometricSeries p e).totalDegree ≤ (e - 1) * p.totalDegree := by
  unfold geometricSeries
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have hi' : i ≤ e - 1 := by
    simp only [Finset.mem_range] at hi
    omega
  exact (MvPolynomial.totalDegree_pow p i).trans (Nat.mul_le_mul_right _ hi')

end P06BooleanRepair

namespace P06StateEquivariance

open P06SubfieldNorm P06FieldSlotRepair P06FieldBlockMerge
  P06FieldRepairEquivariance P06RankedConvolution P06BlockMerge MvPolynomial

noncomputable section

def transformState {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (F : A →+* A) (G : T →+* T) (τ : Fin r ≃ Fin r) (state : State r A T) : State r A T where
  raw s := G (state.raw (relabelSet τ.symm s))
  reduced s := G (state.reduced (relabelSet τ.symm s))
  repair s := F (state.repair (relabelSet τ.symm s))

theorem state_ext {r : ℕ} {A T : Type} {a b : State r A T}
    (hr : a.raw = b.raw) (hd : a.reduced = b.reduced) (hp : a.repair = b.repair) : a = b := by
  cases a; cases b; simp_all

theorem transform_merge {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) (F : A →+* A) (G : T →+* T)
    (hFG : ∀ t, F (ctx.embed t) = ctx.embed (G t))
    (τ : Fin r ≃ Fin r) (a b : State r A T) :
    transformState F G τ (merge ctx a b) =
      merge ctx (transformState F G τ a) (transformState F G τ b) := by
  apply state_ext <;> funext s
  · change G (∑ u ∈ (relabelSet τ.symm s).powerset,
        a.raw u * b.raw (relabelSet τ.symm s \ u)) =
      ∑ u ∈ s.powerset, G (a.raw (relabelSet τ.symm u)) *
        G (b.raw (relabelSet τ.symm (s \ u)))
    rw [map_sum]
    simp_rw [map_mul, relabelSet_sdiff]
    symm
    exact sum_relabelSet T τ s
      (fun u => G (a.raw u) * G (b.raw (relabelSet τ.symm s \ u)))
  · change G (∑ u ∈ (relabelSet τ.symm s).powerset,
        a.reduced u * b.reduced (relabelSet τ.symm s \ u)) =
      ∑ u ∈ s.powerset, G (a.reduced (relabelSet τ.symm u)) *
        G (b.reduced (relabelSet τ.symm (s \ u)))
    rw [map_sum]
    simp_rw [map_mul, relabelSet_sdiff]
    symm
    exact sum_relabelSet T τ s
      (fun u => G (a.reduced u) * G (b.reduced (relabelSet τ.symm s \ u)))
  · change F (∑ u ∈ (relabelSet τ.symm s).powerset,
        (a.repair u * ctx.embed (b.raw (relabelSet τ.symm s \ u)) +
          ctx.embed (a.reduced u) * b.repair (relabelSet τ.symm s \ u))) =
      ∑ u ∈ s.powerset,
        (F (a.repair (relabelSet τ.symm u)) *
            ctx.embed (G (b.raw (relabelSet τ.symm (s \ u)))) +
          ctx.embed (G (a.reduced (relabelSet τ.symm u))) *
            F (b.repair (relabelSet τ.symm (s \ u))))
    rw [map_sum]
    simp_rw [map_add, map_mul, hFG, relabelSet_sdiff]
    symm
    exact sum_relabelSet A τ s
      (fun u => F (a.repair u) * ctx.embed (G (b.raw (relabelSet τ.symm s \ u))) +
        ctx.embed (G (a.reduced u)) * F (b.repair (relabelSet τ.symm s \ u)))

variable (K : Type) [Field K] [CharP K 2]

def fieldTransform {r n : ℕ} (σ : K ≃+* K) (τ : Fin r ≃ Fin r)
    (state : State r (FieldSource K n) (FieldTarget K n)) :
    State r (FieldSource K n) (FieldTarget K n) :=
  transformState (MvPolynomial.map σ.toRingHom) (MvPolynomial.map σ.toRingHom) τ state

def transformRaw {r n : ℕ} (σ : K ≃+* K) (τ : Fin r ≃ Fin r)
    (raw : Subsets r → FieldTarget K n) : Subsets r → FieldTarget K n :=
  fun s => coefficientMap σ (raw (relabelSet τ.symm s))

theorem field_embed_coefficientMap {n : ℕ} (σ : K ≃+* K)
    (p : FieldTarget K n) :
    coefficientMap σ ((fieldContext K n).embed p) =
      (fieldContext K n).embed (coefficientMap σ p) := by
  exact MvPolynomial.map_rename σ.toRingHom Sum.inl p

theorem transform_fieldMerge {r n : ℕ} (σ : K ≃+* K)
    (τ : Fin r ≃ Fin r) (a b : State r (FieldSource K n) (FieldTarget K n)) :
    fieldTransform K σ τ (merge (fieldContext K n) a b) =
      merge (fieldContext K n) (fieldTransform K σ τ a) (fieldTransform K σ τ b) := by
  apply transform_merge
  exact field_embed_coefficientMap K σ

theorem transform_fieldLocal {r n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (τ : Fin r ≃ Fin r) (raw : Subsets r → FieldTarget K n) :
    fieldTransform K σ τ (fieldLocal K raw) = fieldLocal K (transformRaw K σ τ raw) := by
  apply state_ext <;> funext s
  · rfl
  · exact fieldSquarefree_coefficientMap K σ hbase (raw (relabelSet τ.symm s))
  · exact fieldRepair_coefficientMap K σ hbase (raw (relabelSet τ.symm s))

theorem transform_fieldInitial {r n : ℕ} (σ : K ≃+* K) (τ : Fin r ≃ Fin r) :
    fieldTransform K σ τ (fieldInitial K r n) = fieldInitial K r n := by
  apply state_ext <;> funext s
  all_goals
    by_cases hs : s = ∅ <;> simp [fieldTransform, transformState, fieldInitial,
      relabelSet, hs]

theorem transform_fieldRunBlocks {r n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (τ : Fin r ≃ Fin r) (state : State r (FieldSource K n) (FieldTarget K n))
    (blocks : List (Subsets r → FieldTarget K n)) :
    fieldTransform K σ τ (fieldRunBlocks K state blocks) =
      fieldRunBlocks K (fieldTransform K σ τ state) (blocks.map (transformRaw K σ τ)) := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
      simp only [fieldRunBlocks, List.map_cons]
      rw [ih, transform_fieldMerge K, transform_fieldLocal K σ hbase]

/-- Simultaneous coefficient automorphism and label rotation leaves the
computed state invariant when it fixes every actual local block table. -/
theorem fieldRunBlocks_invariant {r n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (τ : Fin r ≃ Fin r) (blocks : List (Subsets r → FieldTarget K n))
    (hblocks : ∀ block ∈ blocks, transformRaw K σ τ block = block) :
    fieldTransform K σ τ
      (fieldRunBlocks K (fieldInitial K r n) blocks) =
      fieldRunBlocks K (fieldInitial K r n) blocks := by
  rw [transform_fieldRunBlocks K σ hbase, transform_fieldInitial K]
  congr 1
  calc
    blocks.map (transformRaw K σ τ) = blocks.map id := by
      apply List.map_congr_left
      intro block hmem
      exact hblocks block hmem
    _ = blocks := List.map_id _

theorem factorBlock_transform {r n : ℕ} (σ : K ≃+* K)
    (τ : Fin r ≃ Fin r) (f : Fin r → FieldTarget K n)
    (hshift : ∀ j, coefficientMap σ (f (τ.symm j)) = f j) :
    transformRaw K σ τ (P06FieldNormExpansion.factorBlock K f) =
      P06FieldNormExpansion.factorBlock K f := by
  funext s
  change (MvPolynomial.map σ.toRingHom)
      (∏ j ∈ (relabelSet τ.symm s), f j) = ∏ j ∈ s, f j
  rw [map_prod]
  simp only [relabelSet, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro j hj
  exact hshift j

theorem orbit_block_state_fixed {r n : ℕ} (σ : K ≃+* K)
    (hbase : ∀ z : ZMod 2, σ (baseMap K z) = baseMap K z)
    (τ : Fin r ≃ Fin r) (fs : List (Fin r → FieldTarget K n))
    (hshift : ∀ f ∈ fs, ∀ j, coefficientMap σ (f (τ.symm j)) = f j) :
    let state := fieldRunBlocks K (fieldInitial K r n)
      (fs.map (P06FieldNormExpansion.factorBlock K))
    coefficientMap σ (state.repair (Finset.univ : Subsets r)) =
      state.repair (Finset.univ : Subsets r) := by
  let blocks := fs.map (P06FieldNormExpansion.factorBlock K)
  have hblocks : ∀ block ∈ blocks, transformRaw K σ τ block = block := by
    intro block hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    exact factorBlock_transform K σ τ f (hshift f hf)
  have hstate := fieldRunBlocks_invariant K σ hbase τ blocks hblocks
  have hrepair := congrArg (fun state => state.repair (Finset.univ : Subsets r)) hstate
  have huniv : relabelSet τ.symm (Finset.univ : Subsets r) = Finset.univ := by
    ext x
    simp [relabelSet]
  simpa [fieldTransform, transformState, coefficientMap, huniv, blocks] using hrepair

theorem field_automorphism_fixes_base (σ : K ≃+* K) (z : ZMod 2) :
    σ (baseMap K z) = baseMap K z := by
  by_cases hz : z = 0
  · simp [hz, baseMap]
  · have h := P06BooleanRepair.binary_nonzero_eq_one z hz
    simp [h, baseMap]

theorem coefficient_orbit_step {r n : ℕ} (hr : 0 < r) (σ : K ≃+* K)
    (hperiod : ∀ x : K, (σ ^ r) x = x) (p : FieldTarget K n) (i : Fin r) :
    coefficientMap σ (coefficientMap (σ ^ i.val) p) =
      coefficientMap (σ ^ (finRotate r i).val) p := by
  have hcomp : coefficientMap σ (coefficientMap (σ ^ i.val) p) =
      coefficientMap (σ ^ (i.val + 1)) p := by
    apply MvPolynomial.ext
    intro e
    rw [coeff_coefficientMap, coeff_coefficientMap, coeff_coefficientMap]
    rw [pow_succ']
    rfl
  rw [hcomp]
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
      by_cases hi : i.val < r
      · have hrot : (finRotate (r + 1) i).val = i.val + 1 := by
          cases i with
          | mk i hilt => simpa using congrArg Fin.val (finRotate_of_lt hi)
        rw [hrot]
      · have hilast : i.val = r := by have h := i.isLt; omega
        have hlast : i = Fin.last r := Fin.ext hilast
        have hrot : (finRotate (r + 1) i).val = 0 := by
          rw [hlast, finRotate_last]
          rfl
        rw [hrot, hilast]
        apply MvPolynomial.ext
        intro e
        rw [coeff_coefficientMap, coeff_coefficientMap]
        simpa using hperiod (MvPolynomial.coeff e p)

theorem field_orbit_repair_fixed {r n : ℕ} (hr : 0 < r) (σ : K ≃+* K)
    (hperiod : ∀ x : K, (σ ^ r) x = x) (blocks : List (FieldTarget K n)) :
    let state := fieldRunBlocks K (fieldInitial K r n)
      ((blocks.map (P06FieldNormExpansion.coefficientOrbitBlock K σ)).map
        (P06FieldNormExpansion.factorBlock K))
    coefficientMap σ (state.repair (Finset.univ : Subsets r)) =
      state.repair (Finset.univ : Subsets r) := by
  apply orbit_block_state_fixed K σ (field_automorphism_fixes_base K σ) (finRotate r)
  intro f hf j
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  have h := coefficient_orbit_step K hr σ hperiod p ((finRotate r).symm j)
  rw [Equiv.apply_symm_apply] at h
  simpa only [P06FieldNormExpansion.coefficientOrbitBlock] using h

end
end P06StateEquivariance

namespace P06NormOrbitCircuitBridge

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06FieldBlockMerge
  P06FieldBlockOutput P06FieldNormExpansion P06FieldNormBlocks P06FieldDisjointBlocks
  P06BlockMerge P06RankedConvolution P06RankedCircuit P06TableCircuit
  P06MergeCircuit P06IteratedMergeCircuit

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

theorem fieldSource_char_two {n : ℕ} (x : FieldSource K n) : x + x = 0 := by
  have htwo : (2 : FieldSource K n) = 0 := by
    change MvPolynomial.C (2 : K) = 0
    have hc : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [hc]
    simp
  calc
    x + x = (2 : FieldSource K n) * x := by ring
    _ = 0 := by rw [htwo]; simp

theorem runStates_fieldLocal {r n : ℕ}
    (state : State r (FieldSource K n) (FieldTarget K n))
    (blocks : List (Subsets r → FieldTarget K n)) :
    runStates (fieldContext K n) state (blocks.map (fieldLocal K)) =
      fieldRunBlocks K state blocks := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
      simp only [List.map_cons, runStates, fieldRunBlocks]
      exact ih _

theorem raw_state_is_orbit {r n : ℕ} (σ : K ≃+* K)
    (blocks : List (NormBlock K n)) :
    let state := fieldRunBlocks K (fieldInitial K r n)
      ((blocks.map (supportedOrbitBlock K (r := r) σ)).map FieldSupportedBlock.raw)
    state.raw (Finset.univ : Subsets r) =
      coefficientOrbitNorm σ (blocks.map NormBlock.poly).sum r := by
  have h := field_raw_coefficient_orbit K σ (blocks.map NormBlock.poly)
    (Finset.univ : Subsets r)
  have hraw : (fieldRunBlocks K (fieldInitial K r n)
      ((blocks.map (supportedOrbitBlock K (r := r) σ)).map FieldSupportedBlock.raw)).raw
        (Finset.univ : Subsets r) =
      ∏ j : Fin r, coefficientMap (σ ^ j.val) (blocks.map NormBlock.poly).sum := by
    simpa [List.map_map, Function.comp_def, supportedOrbitBlock] using h
  change (fieldRunBlocks K (fieldInitial K r n)
    ((blocks.map (supportedOrbitBlock K σ)).map FieldSupportedBlock.raw)).raw
      (Finset.univ : Subsets r) = _
  rw [hraw]
  unfold coefficientOrbitNorm
  rw [Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  have hlt : i < r := Finset.mem_range.mp hi
  simp [hlt]

theorem orbit_bank_output {α κ : Type} {r n : ℕ} (σ : K ≃+* K)
    (blocks : List (NormBlock K n))
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ blocks, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n) (fieldLocal K ((supportedOrbitBlock K (r := r) σ b).raw)) x) :
    (runMerges bank (blocks.map selector)).value
      (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr (.repair, Finset.univ)) =
    (fieldRunBlocks K (fieldInitial K r n)
      ((blocks.map (supportedOrbitBlock K (r := r) σ)).map FieldSupportedBlock.raw)).repair
        (Finset.univ : Subsets r) := by
  let entries := blocks.map fun b =>
    (selector b, fieldLocal K ((supportedOrbitBlock K (r := r) σ b).raw))
  have hentry : ∀ entry ∈ entries, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (entry.1 x)) =
        stateOutput (fieldContext K n) entry.2 x := by
    intro entry hm x
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact hlocals b hb x
  have hrun := runMerges_state (fieldSource_char_two K) (fieldContext K n) ρ
    entries bank (fieldInitial K r n) hinit hentry (.repair, Finset.univ)
  have heq : entries.map Prod.snd =
      ((blocks.map (supportedOrbitBlock K (r := r) σ)).map FieldSupportedBlock.raw).map
        (fieldLocal K) := by
    simp [entries, List.map_map, Function.comp_def]
  rw [heq, runStates_fieldLocal] at hrun
  simpa [entries, List.map_map, Function.comp_def, stateOutput] using hrun

/-- The actual shared merge DAG produces the field-level norm repair with both
ordinary substitution identities. Local-table DAGs are an explicit input bank:
the separate local construction must account for their size. -/
theorem orbit_repair_from_local_bank {α κ : Type} {r n d : ℕ}
    (σ : K ≃+* K) (blocks : List (NormBlock K n))
    (hpair : PairwiseDisjoint K (blocks.map (supportedOrbitBlock K (r := r) σ)))
    (hdegree : ∀ b ∈ blocks, b.poly.totalDegree ≤ d)
    (hraw : ∀ ρ : Fin n → K, (∀ i, ρ i = 0 ∨ ρ i = 1) →
      MvPolynomial.aeval ρ (coefficientOrbitNorm σ (blocks.map NormBlock.poly).sum r) = 1)
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ blocks, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n) (fieldLocal K ((supportedOrbitBlock K (r := r) σ b).raw)) x) :
    let output := runMerges bank (blocks.map selector)
    let repair := output.value (Nat.castRingHom (FieldSource K n)) ρ
      (Sum.inr (.repair, Finset.univ))
    fieldZeroEval K n repair = 0 ∧
      fieldGeneratorEval K n repair = 1 + coefficientOrbitNorm σ (blocks.map NormBlock.poly).sum r ∧
      FieldSlotLinear K repair ∧ repair.totalDegree ≤ r * d ∧
      output.size = bank.size + blocks.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) := by
  let state := fieldRunBlocks K (fieldInitial K r n)
    ((blocks.map (supportedOrbitBlock K (r := r) σ)).map FieldSupportedBlock.raw)
  have houtput : (runMerges bank (blocks.map selector)).value
      (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr (.repair, Finset.univ)) =
      state.repair (Finset.univ : Subsets r) :=
    orbit_bank_output K σ blocks selector bank ρ hinit hlocals
  have hdegree' : ∀ b ∈ blocks.map (supportedOrbitBlock K (r := r) σ), ∀ s,
      (b.raw s).totalDegree ≤ s.card * d := by
    intro item hmem s
    obtain ⟨original, horiginal, heq⟩ := List.mem_map.mp hmem
    subst item
    exact orbit_block_degree K σ original (hdegree original horiginal) s
  have hraw' : ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.aeval v (state.raw (Finset.univ : Subsets r)) = 1 := by
    intro v hv
    rw [show state.raw (Finset.univ : Subsets r) =
      coefficientOrbitNorm σ (blocks.map NormBlock.poly).sum r from raw_state_is_orbit K σ blocks]
    exact hraw v hv
  have hcert := field_disjoint_block_certificate K
    (blocks.map (supportedOrbitBlock K (r := r) σ)) hpair hdegree' hraw'
  change fieldZeroEval K n (state.repair (Finset.univ : Subsets r)) = 0 ∧
      fieldGeneratorEval K n (state.repair (Finset.univ : Subsets r)) =
        1 + state.raw (Finset.univ : Subsets r) ∧
      FieldSlotLinear K (state.repair (Finset.univ : Subsets r)) ∧
      (state.repair (Finset.univ : Subsets r)).totalDegree ≤ r * d at hcert
  dsimp only
  rw [houtput]
  refine ⟨hcert.1, ?_, hcert.2.2.1, hcert.2.2.2, ?_⟩
  · rw [hcert.2.1, raw_state_is_orbit K σ blocks]
  · simpa using runMerges_size bank (blocks.map selector)

end
end P06NormOrbitCircuitBridge

namespace P06OrbitBankRaw

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06FieldBlockMerge
  P06FieldNormExpansion P06FieldNormBlocks P06FieldDisjointBlocks
  P06BlockMerge P06RankedConvolution P06RankedCircuit P06TableCircuit
  P06MergeCircuit P06IteratedMergeCircuit P06NormOrbitCircuitBridge

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

theorem orbit_bank_raw {α κ : Type} {r n : ℕ} (σ : K ≃+* K)
    (blocks : List (NormBlock K n)) (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ blocks, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n) (fieldLocal K ((supportedOrbitBlock K (r := r) σ b).raw)) x) :
    (runMerges bank (blocks.map selector)).value
      (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr (.raw, Finset.univ)) =
        (fieldContext K n).embed (coefficientOrbitNorm σ (blocks.map NormBlock.poly).sum r) := by
  let entries := blocks.map fun b =>
    (selector b, fieldLocal K ((supportedOrbitBlock K (r := r) σ b).raw))
  have hentry : ∀ entry ∈ entries, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (entry.1 x)) =
        stateOutput (fieldContext K n) entry.2 x := by
    intro entry hm x
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact hlocals b hb x
  have hrun := runMerges_state (fieldSource_char_two K) (fieldContext K n) ρ
    entries bank (fieldInitial K r n) hinit hentry (.raw, Finset.univ)
  have heq : entries.map Prod.snd =
      ((blocks.map (supportedOrbitBlock K (r := r) σ)).map FieldSupportedBlock.raw).map
        (fieldLocal K) := by
    simp [entries, List.map_map, Function.comp_def]
  rw [heq, runStates_fieldLocal] at hrun
  have hraw := raw_state_is_orbit K (r := r) σ blocks
  change _ = (fieldContext K n).embed _ at hrun
  rw [hraw] at hrun
  simpa [entries, List.map_map, Function.comp_def, stateOutput] using hrun

end
end P06OrbitBankRaw

namespace P06FieldNormValue

open P06SubfieldNorm P06FieldSlotRepair P06FieldNormExpansion MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

theorem coefficientMap_eval_boolean {n : ℕ} (σ : K ≃+* K)
    (ρ : Fin n → K) (hρ : ∀ i, ρ i = 0 ∨ ρ i = 1) (p : FieldTarget K n) :
    MvPolynomial.eval ρ (coefficientMap σ p) = σ (MvPolynomial.eval ρ p) := by
  have hfix : (σ.toRingHom ∘ ρ) = ρ := by
    funext i
    simp only [Function.comp_apply]
    rcases hρ i with h | h <;> simp [h]
  have h := MvPolynomial.map_eval σ.toRingHom ρ p
  rw [hfix] at h
  exact h.symm

theorem orbitNorm_eval_boolean {n : ℕ} (σ : K ≃+* K)
    (ρ : Fin n → K) (hρ : ∀ i, ρ i = 0 ∨ ρ i = 1)
    (p : FieldTarget K n) (r : ℕ) :
    MvPolynomial.eval ρ (coefficientOrbitNorm σ p r) =
      ∏ i ∈ Finset.range r, (σ ^ i) (MvPolynomial.eval ρ p) := by
  unfold coefficientOrbitNorm
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact coefficientMap_eval_boolean K (σ ^ i) ρ hρ p

end
end P06FieldNormValue

namespace P06FrobeniusOrbit

open scoped BigOperators

variable {R : Type} [CommMonoid R]

theorem iterate_map_mul (θ : R →* R) (i : ℕ) (x y : R) :
    ((θ : R → R)^[i]) (x * y) = ((θ : R → R)^[i]) x * ((θ : R → R)^[i]) y := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]

theorem orbitProduct_mul (θ : R →* R) (n : ℕ) (x y : R) :
    orbitProduct θ n (x * y) = orbitProduct θ n x * orbitProduct θ n y := by
  unfold orbitProduct
  simp_rw [iterate_map_mul]
  exact Finset.prod_mul_distrib

theorem fixed_at_multiple (θ : R →* R) (r e : ℕ) (x : R)
    (hfixed : ((θ : R → R)^[r]) x = x) : ((θ : R → R)^[r * e]) x = x := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hfixed, ih]

/-- Grouping periodic conjugates by residue gives a precise power identity. -/
theorem orbitProduct_repeat (θ : R →* R) (r e : ℕ) (x : R)
    (hfixed : ((θ : R → R)^[r]) x = x) :
    orbitProduct θ (r * e) x = orbitProduct θ r x ^ e := by
  induction e with
  | zero => simp [orbitProduct]
  | succ e ih =>
      rw [Nat.mul_succ]
      unfold orbitProduct at *
      rw [Finset.prod_range_add, ih, pow_succ]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.add_comm, Function.iterate_add_apply, fixed_at_multiple θ r e x hfixed]

/-- A complete periodic orbit product is fixed by the endomorphism. -/
theorem orbitProduct_fixed (θ : R →* R) (r : ℕ) (x : R)
    (hfixed : ((θ : R → R)^[r]) x = x) :
    θ (orbitProduct θ r x) = orbitProduct θ r x := by
  cases r with
  | zero => simp [orbitProduct]
  | succ r =>
      unfold orbitProduct
      rw [map_prod]
      simp_rw [← Function.iterate_succ_apply']
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      simpa using congrArg
        (fun y => (∏ i ∈ Finset.range r, ((θ : R → R)^[i + 1]) x) * y) hfixed

/-- The scalar must have norm one; it is not silently assumed. -/
theorem scaled_orbit_descent (θ : R →* R) (r e : ℕ) (scalar x : R)
    (hfixed : ((θ : R → R)^[r]) x = x)
    (hscalar : orbitProduct θ (r * e) scalar = 1) :
    orbitProduct θ (r * e) (scalar * x) = orbitProduct θ r x ^ e := by
  rw [orbitProduct_mul, hscalar, one_mul, orbitProduct_repeat θ r e x hfixed]

end P06FrobeniusOrbit

namespace P06CoefficientFrobenius

open MvPolynomial P06FrobeniusOrbit

variable {σ K E : Type} [CommSemiring K] [CommSemiring E]

/-- Coefficient Frobenius fixes variables: it is not polynomial squaring. -/
theorem coeff_iterate (θ : E →+* E) (n : ℕ) (p : MvPolynomial σ E) (d : σ →₀ ℕ) :
    coeff d (((coefficientMap θ : MvPolynomial σ E → MvPolynomial σ E)^[n]) p) =
      ((θ : E → E)^[n]) (coeff d p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change coeff d (map θ (((coefficientMap θ : MvPolynomial σ E → MvPolynomial σ E)^[n]) p)) = _
      rw [coeff_map, ih, Function.iterate_succ_apply']

/-- A polynomial descended from fixed coefficients has the same period. -/
theorem descended_polynomial_fixed (θ : E →+* E) (r : ℕ) (embed : K →+* E)
    (hfixed : ∀ a : K, ((θ : E → E)^[r]) (embed a) = embed a)
    (u : MvPolynomial σ K) :
    ((coefficientMap θ : MvPolynomial σ E → MvPolynomial σ E)^[r]) (map embed u) =
      map embed u := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_iterate, coeff_map]
  exact hfixed _

/-- Precise coefficient-orbit grouping under an explicit scalar norm-one premise. -/
theorem descended_scaled_norm (θ : E →+* E) (r e : ℕ) (embed : K →+* E)
    (hfixed : ∀ a : K, ((θ : E → E)^[r]) (embed a) = embed a)
    (u : MvPolynomial σ K) (scalar : MvPolynomial σ E)
    (hscalar : orbitProduct (coefficientMap θ).toMonoidHom (r * e) scalar = 1) :
    orbitProduct (coefficientMap θ).toMonoidHom (r * e) (scalar * map embed u) =
      orbitProduct (coefficientMap θ).toMonoidHom r (map embed u) ^ e := by
  exact scaled_orbit_descent (coefficientMap θ).toMonoidHom r e scalar (map embed u)
    (descended_polynomial_fixed θ r embed hfixed u) hscalar

end P06CoefficientFrobenius

namespace P06FiniteFieldNorm

open MvPolynomial P06FrobeniusOrbit P06CoefficientFrobenius

variable {σ K E : Type} [Field K] [Fintype K] [CharP K 2]
variable [Field E] [Fintype E] [CharP E 2]

noncomputable section

local instance : DecidableEq E := Classical.decEq E

/-- Every element of the stated finite subfield has Frobenius period r. -/
theorem embedded_frobenius_period (r : ℕ) (hcard : Fintype.card K = 2 ^ r)
    (embed : K →+* E) (a : K) :
    ((frobenius E 2 : E → E)^[r]) (embed a) = embed a := by
  rw [iterate_frobenius, ← map_pow, ← hcard, FiniteField.pow_card]

/-- The absolute Frobenius orbit product of a nonzero scalar is one. -/
theorem absolute_scalar_norm_one (m : ℕ) (hcard : Fintype.card E = 2 ^ m)
    (a : E) (ha : a ≠ 0) :
    orbitProduct (frobenius E 2).toMonoidHom m a = 1 := by
  have hperiod : ((frobenius E 2 : E → E)^[m]) a = a := by
    rw [iterate_frobenius, ← hcard, FiniteField.pow_card]
  have hnonzero : orbitProduct (frobenius E 2).toMonoidHom m a ≠ 0 := by
    unfold orbitProduct
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    change ((frobenius E 2 : E → E)^[i]) a ≠ 0
    rw [iterate_frobenius]
    exact pow_ne_zero _ ha
  have hfixed := orbitProduct_fixed (frobenius E 2).toMonoidHom m a hperiod
  change (frobenius E 2) (orbitProduct (frobenius E 2).toMonoidHom m a) =
    orbitProduct (frobenius E 2).toMonoidHom m a at hfixed
  have hmul : orbitProduct (frobenius E 2).toMonoidHom m a *
      orbitProduct (frobenius E 2).toMonoidHom m a =
      orbitProduct (frobenius E 2).toMonoidHom m a * 1 := by
    simpa only [frobenius_def, pow_two, mul_one] using hfixed
  exact mul_left_cancel₀ hnonzero hmul

theorem coefficient_iterate_C (θ : E →+* E) (n : ℕ) (a : E) :
    ((coefficientMap θ : MvPolynomial σ E → MvPolynomial σ E)^[n]) (C a) =
      C (((θ : E → E)^[n]) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact map_C _ _

theorem coefficient_orbit_C (θ : E →+* E) (n : ℕ) (a : E) :
    orbitProduct (coefficientMap θ).toMonoidHom n (C a : MvPolynomial σ E) =
      C (orbitProduct θ.toMonoidHom n a) := by
  unfold orbitProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact coefficient_iterate_C θ i a

/-- The scalar norm-one premise used by coefficient descent holds for every
nonzero scalar in the stated finite characteristic-two field. -/
theorem absolute_constant_norm_one (m : ℕ) (hcard : Fintype.card E = 2 ^ m)
    (a : E) (ha : a ≠ 0) :
    orbitProduct (coefficientMap (frobenius E 2)).toMonoidHom m
      (C a : MvPolynomial σ E) = 1 := by
  rw [coefficient_orbit_C, absolute_scalar_norm_one m hcard a ha, map_one]

/-- Finite-field instance of the complete scaled orbit grouping identity. -/
theorem absolute_norm_subfield (r e : ℕ)
    (hK : Fintype.card K = 2 ^ r) (hE : Fintype.card E = 2 ^ (r * e))
    (embed : K →+* E) (u : MvPolynomial σ K) (a : E) (ha : a ≠ 0) :
    orbitProduct (coefficientMap (frobenius E 2)).toMonoidHom (r * e)
        (C a * map embed u) =
      orbitProduct (coefficientMap (frobenius E 2)).toMonoidHom r (map embed u) ^ e := by
  exact descended_scaled_norm (frobenius E 2) r e embed
    (embedded_frobenius_period r hK embed) u (C a)
    (absolute_constant_norm_one (r * e) hE a ha)

noncomputable def binaryCandidate (p : MvPolynomial σ E) : MvPolynomial σ (ZMod 2) := by
  classical
  exact AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapRange (fun a : E => if a = 0 then (0 : ZMod 2) else 1)
      (by simp) (AddMonoidAlgebra.coeff p)

theorem binaryCandidate_coeff (p : MvPolynomial σ E) (d : σ →₀ ℕ) :
    coeff d (binaryCandidate p) = if coeff d p = 0 then (0 : ZMod 2) else 1 := by
  classical
  change Finsupp.mapRange (fun a : E => if a = 0 then (0 : ZMod 2) else 1)
    (by simp) (AddMonoidAlgebra.coeff p) d = _
  rw [Finsupp.mapRange_apply]
  rfl

/-- A polynomial fixed by coefficient squaring really comes from F₂[x]. -/
theorem fixed_polynomial_descends (p : MvPolynomial σ E)
    (hp : coefficientMap (frobenius E 2) p = p) :
    map (ZMod.castHom (dvd_refl 2) E) (binaryCandidate p) = p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_map, binaryCandidate_coeff]
  have hsquare : coeff d p * coeff d p = coeff d p := by
    have h := congrArg (coeff d) hp
    change coeff d (map (frobenius E 2) p) = coeff d p at h
    rw [coeff_map] at h
    simpa only [frobenius_def, pow_two] using h
  by_cases hzero : coeff d p = 0
  · simp [hzero]
  · have hone : coeff d p = 1 := by
      apply mul_left_cancel₀ hzero
      simpa using hsquare
    simp [hzero, hone]

end

end P06FiniteFieldNorm

namespace P06FiniteOrbitValue

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06FieldNormValue
  P06FiniteFieldNorm P06FrobeniusOrbit

variable (K : Type) [Field K] [Fintype K] [CharP K 2]

noncomputable section

local instance : Algebra (ZMod 2) K := ZMod.algebra K 2

theorem finiteFrobenius_apply (x : K) : finiteFrobenius K x = x ^ 2 := by
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K) x = x ^ 2
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

theorem finiteFrobenius_pow (i : ℕ) (x : K) :
    ((finiteFrobenius K) ^ i) x = ((frobenius K 2 : K → K)^[i]) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [pow_succ']
      change finiteFrobenius K (((finiteFrobenius K) ^ i) x) = _
      rw [ih, Function.iterate_succ_apply']
      exact finiteFrobenius_apply K _

theorem finiteFrobenius_period (r : ℕ) (hcard : Fintype.card K = 2 ^ r) (x : K) :
    ((finiteFrobenius K) ^ r) x = x := by
  rw [finiteFrobenius_pow, iterate_frobenius, ← hcard, FiniteField.pow_card]

theorem finite_orbit_boolean_one {n : ℕ} (r : ℕ) (hcard : Fintype.card K = 2 ^ r)
    (p : FieldTarget K n) (ρ : Fin n → K) (hρ : ∀ i, ρ i = 0 ∨ ρ i = 1)
    (hnonzero : MvPolynomial.eval ρ p ≠ 0) :
    MvPolynomial.aeval ρ (coefficientOrbitNorm (finiteFrobenius K) p r) = 1 := by
  change MvPolynomial.eval ρ (coefficientOrbitNorm (finiteFrobenius K) p r) = 1
  rw [orbitNorm_eval_boolean K (finiteFrobenius K) ρ hρ p r]
  have hprod : (∏ i ∈ Finset.range r, ((finiteFrobenius K) ^ i) (MvPolynomial.eval ρ p)) =
      orbitProduct (frobenius K 2).toMonoidHom r (MvPolynomial.eval ρ p) := by
    unfold orbitProduct
    apply Finset.prod_congr rfl
    intro i hi
    exact finiteFrobenius_pow K i _
  rw [hprod, absolute_scalar_norm_one r hcard _ hnonzero]

end
end P06FiniteOrbitValue

namespace P06FiniteNormBank

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06FieldBlockMerge
  P06FieldNormExpansion P06FieldNormBlocks P06FieldDisjointBlocks
  P06BlockMerge P06RankedConvolution P06RankedCircuit P06TableCircuit
  P06MergeCircuit P06IteratedMergeCircuit P06NormOrbitCircuitBridge
  P06StateEquivariance P06FiniteOrbitValue

noncomputable section
variable (K : Type) [Field K] [Fintype K] [CharP K 2]

theorem finite_norm_boolean_value {n : ℕ} (r : ℕ) (hcard : Fintype.card K = 2 ^ r)
    (p : FieldTarget K n)
    (hnonzero : ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v p ≠ 0) :
    ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.aeval v (coefficientOrbitNorm (finiteFrobenius K) p r) = 1 := by
  intro v hv
  exact finite_orbit_boolean_one K r hcard p v hv (hnonzero v hv)

theorem finite_bank_repair_fixed {α κ : Type} {r n : ℕ}
    (hcard : Fintype.card K = 2 ^ r) (blocks : List (NormBlock K n))
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ blocks, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n)
          (fieldLocal K ((supportedOrbitBlock K (r := r) (finiteFrobenius K) b).raw)) x) :
    let repair := (runMerges bank (blocks.map selector)).value
      (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr (.repair, Finset.univ))
    coefficientMap (finiteFrobenius K) repair = repair := by
  have hr : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    have hc := Fintype.one_lt_card (α := K)
    rw [hcard, hz] at hc
    norm_num at hc
  dsimp only
  rw [orbit_bank_output K (finiteFrobenius K) blocks selector bank ρ hinit hlocals]
  have h := field_orbit_repair_fixed K hr (finiteFrobenius K)
    (finiteFrobenius_period K r hcard) (blocks.map NormBlock.poly)
  simpa [List.map_map, Function.comp_def, supportedOrbitBlock, coefficientOrbitBlock] using h

end
end P06FiniteNormBank

namespace P06SlotDescent

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06SlotLinearity
  P06FiniteFieldNorm P06CoefficientFrobenius P06FiniteOrbitValue

noncomputable section
variable (K : Type) [Field K] [Fintype K] [CharP K 2]

def selectMap {n : ℕ} (i : Fin n) : SlotVars n → FieldTarget K n :=
  Sum.elim (fun j => X j) (fun j => if j = i then 1 else 0)

def selectSlot {n : ℕ} (i : Fin n) : FieldSource K n →+* FieldTarget K n :=
  (MvPolynomial.aeval (selectMap K i)).toRingHom

theorem selectSlot_form {n : ℕ} (coeff : Fin n → FieldTarget K n) (i : Fin n) :
    selectSlot K i (fieldSlotForm K coeff) = coeff i := by
  classical
  simp [selectSlot, fieldSlotForm, fieldLift, MvPolynomial.bind₁_rename, selectMap]

theorem selectSlot_coefficientMap {n : ℕ} (σ : K ≃+* K)
    (i : Fin n) (p : FieldSource K n) :
    MvPolynomial.map σ.toRingHom (selectSlot K i p) =
      selectSlot K i (MvPolynomial.map σ.toRingHom p) := by
  change MvPolynomial.map σ.toRingHom (MvPolynomial.bind₁ (selectMap K i) p) =
    MvPolynomial.bind₁ (selectMap K i) (MvPolynomial.map σ.toRingHom p)
  rw [MvPolynomial.map_bind₁]
  have hmap : (fun j => MvPolynomial.map σ.toRingHom (selectMap K i j)) = selectMap K i := by
    funext j
    cases j with
    | inl j => simp [selectMap]
    | inr j => by_cases h : j = i <;> simp [selectMap, h]
  rw [hmap]

theorem selectSlot_reconstruct {n : ℕ} {p : FieldSource K n}
    (hp : FieldSlotLinear K p) :
    fieldSlotForm K (fun i => selectSlot K i p) = p := by
  obtain ⟨coeff, rfl⟩ := hp
  congr 1
  funext i
  exact selectSlot_form K coeff i

theorem frobenius_equiv_ringHom : (finiteFrobenius K).toRingHom = frobenius K 2 := by
  ext x
  exact finiteFrobenius_apply K x

theorem field_slotLinear_binary_descent {n : ℕ} (p : FieldSource K n)
    (hlinear : FieldSlotLinear K p)
    (hfixed : MvPolynomial.map (finiteFrobenius K).toRingHom p = p) :
    ∃ q : SlotPoly n, SlotLinear q ∧ mapSlot K q = p := by
  let coeff : Fin n → TargetPoly n := fun i => binaryCandidate (selectSlot K i p)
  have hcoeff : ∀ i, mapTarget K (coeff i) = selectSlot K i p := by
    intro i
    apply fixed_polynomial_descends
    change MvPolynomial.map (frobenius K 2) (selectSlot K i p) = _
    rw [← frobenius_equiv_ringHom K, selectSlot_coefficientMap K,
      hfixed]
  refine ⟨slotForm coeff, ⟨coeff, rfl⟩, ?_⟩
  have hmap : mapSlot K (slotForm coeff) = fieldSlotForm K (fun i => mapTarget K (coeff i)) := by
    simp [mapSlot, slotForm, fieldSlotForm, fieldLift, mapTarget, liftTargetPoly,
      map_sum, map_mul, MvPolynomial.map_rename]
  rw [hmap]
  simp_rw [hcoeff]
  exact selectSlot_reconstruct K hlinear

end
end P06SlotDescent

namespace P06NormCertificate

open MvPolynomial P06SubfieldNorm  P06BooleanRepair
open P06FrobeniusOrbit P06CoefficientFrobenius P06FiniteFieldNorm

variable {E : Type} [Field E] [Fintype E] [CharP E 2]

noncomputable section

theorem map_totalDegree_le {R S σ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

theorem map_totalDegree_eq {R S σ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (map f p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective p hf]

end
end P06NormCertificate

namespace P06BinaryNormBank

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06SlotLinearity
  P06FiniteFieldNorm P06CoefficientFrobenius P06FiniteOrbitValue P06FiniteNormBank
  P06FieldNormBlocks P06FieldDisjointBlocks P06FieldBlockMerge P06RankedConvolution
  P06RankedCircuit P06TableCircuit P06MergeCircuit P06IteratedMergeCircuit
  P06NormOrbitCircuitBridge P06SlotDescent P06NormCertificate

noncomputable section
variable (K : Type) [Field K] [Fintype K] [CharP K 2]

/-- Binary, slot-linear descent of the actual shared field-orbit repair DAG.
The initial bank must really construct every local table; its cost is explicit
and is not included in the separately counted subset merges. -/
theorem binary_norm_repair_from_local_bank {α κ : Type} {r n d : ℕ}
    (hcard : Fintype.card K = 2 ^ r) (blocks : List (NormBlock K n))
    (hpair : PairwiseDisjoint K
      (blocks.map (supportedOrbitBlock K (r := r) (finiteFrobenius K))))
    (hdegree : ∀ b ∈ blocks, b.poly.totalDegree ≤ d)
    (hnonzero : ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (blocks.map NormBlock.poly).sum ≠ 0)
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ blocks, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n)
          (fieldLocal K ((supportedOrbitBlock K (r := r) (finiteFrobenius K) b).raw)) x) :
    let output := runMerges bank (blocks.map selector)
    let fieldRepair := output.value (Nat.castRingHom (FieldSource K n)) ρ
      (Sum.inr (.repair, Finset.univ))
    let norm := coefficientOrbitNorm (finiteFrobenius K) (blocks.map NormBlock.poly).sum r
    ∃ repair : SlotPoly n,
      SlotLinear repair ∧ mapSlot K repair = fieldRepair ∧
      zeroSlotEval n repair = 0 ∧
      generatorSlotEval n repair = 1 + binaryCandidate norm ∧
      repair.totalDegree ≤ r * d ∧
      output.size = bank.size + blocks.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) := by
  let σ := finiteFrobenius K
  let output := runMerges bank (blocks.map selector)
  let fieldRepair := output.value (Nat.castRingHom (FieldSource K n)) ρ
    (Sum.inr (.repair, Finset.univ))
  let norm := coefficientOrbitNorm σ (blocks.map NormBlock.poly).sum r
  have hr : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    have hc := Fintype.one_lt_card (α := K)
    rw [hcard, hz] at hc
    norm_num at hc
  have hvalue := finite_norm_boolean_value K r hcard (blocks.map NormBlock.poly).sum hnonzero
  have hcert := orbit_repair_from_local_bank K σ blocks hpair hdegree hvalue
    selector bank ρ hinit hlocals
  change fieldZeroEval K n fieldRepair = 0 ∧
    fieldGeneratorEval K n fieldRepair = 1 + norm ∧
    FieldSlotLinear K fieldRepair ∧ fieldRepair.totalDegree ≤ r * d ∧
    output.size = bank.size + blocks.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) at hcert
  have hfixed : MvPolynomial.map σ.toRingHom fieldRepair = fieldRepair :=
    finite_bank_repair_fixed K hcard blocks selector bank ρ hinit hlocals
  obtain ⟨repair, hlinear, hmap⟩ := field_slotLinear_binary_descent K fieldRepair hcert.2.2.1 hfixed
  have hnormfixed : P06CoefficientFrobenius.coefficientMap (frobenius K 2) norm = norm := by
    change MvPolynomial.map (frobenius K 2) norm = norm
    rw [← frobenius_equiv_ringHom K]
    exact coefficientOrbitNorm_fixed σ _ r hr (finiteFrobenius_period K r hcard)
  have hnormmap : mapTarget K (binaryCandidate norm) = norm :=
    fixed_polynomial_descends norm hnormfixed
  have hinj : Function.Injective (MvPolynomial.map (baseMap K) : TargetPoly n → FieldTarget K n) :=
    MvPolynomial.map_injective (baseMap K) (ZMod.castHom_injective K)
  have hzero : zeroSlotEval n repair = 0 := by
    apply hinj
    change mapTarget K (zeroSlotEval n repair) = mapTarget K 0
    rw [← zero_mapSlot K repair, hmap, hcert.1]
    simp [mapTarget]
  have hgen : generatorSlotEval n repair = 1 + binaryCandidate norm := by
    apply hinj
    change mapTarget K (generatorSlotEval n repair) = mapTarget K (1 + binaryCandidate norm)
    rw [← generator_mapSlot K repair, hmap, hcert.2.1]
    change 1 + norm = MvPolynomial.map (baseMap K) (1 + binaryCandidate norm)
    rw [map_add, map_one]
    change 1 + norm = 1 + mapTarget K (binaryCandidate norm)
    rw [hnormmap]
  have hdeg : repair.totalDegree ≤ r * d := by
    have hdegmap := map_totalDegree_eq (baseMap K) (ZMod.castHom_injective K) repair
    change (mapSlot K repair).totalDegree = repair.totalDegree at hdegmap
    rw [← hdegmap, hmap]
    exact hcert.2.2.2.1
  exact ⟨repair, hlinear, hmap, hzero, hgen, hdeg, hcert.2.2.2.2⟩

end
end P06BinaryNormBank

namespace P06NormOrbitDescent

open MvPolynomial P06SubfieldNorm P06FiniteOrbitValue P06FiniteFieldNorm
  P06FrobeniusOrbit P06CoefficientFrobenius P06NormCertificate

noncomputable section
variable {K E : Type} [Field K] [Fintype K] [CharP K 2]
  [Field E] [Fintype E] [CharP E 2]

theorem orbitTerm_map {n : ℕ} (embed : K →+* E) (p : MvPolynomial (Fin n) K) (i : ℕ) :
    MvPolynomial.map embed (P06SubfieldNorm.coefficientMap ((finiteFrobenius K) ^ i) p) =
      (((P06CoefficientFrobenius.coefficientMap (frobenius E 2) :
        MvPolynomial (Fin n) E → MvPolynomial (Fin n) E)^[i]) (MvPolynomial.map embed p)) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_map, P06SubfieldNorm.coeff_coefficientMap, coeff_iterate, coeff_map]
  rw [finiteFrobenius_pow, iterate_frobenius, iterate_frobenius, map_pow]

theorem norm_map {n : ℕ} (embed : K →+* E) (p : MvPolynomial (Fin n) K) (r : ℕ) :
    MvPolynomial.map embed (coefficientOrbitNorm (finiteFrobenius K) p r) =
      orbitProduct (P06CoefficientFrobenius.coefficientMap (frobenius E 2)).toMonoidHom r
        (MvPolynomial.map embed p) := by
  unfold coefficientOrbitNorm orbitProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact orbitTerm_map embed p i

theorem finite_norm_degree {n : ℕ} (r d : ℕ) (p : MvPolynomial (Fin n) K)
    (hp : p.totalDegree ≤ d) :
    (coefficientOrbitNorm (finiteFrobenius K) p r).totalDegree ≤ r * d := by
  unfold coefficientOrbitNorm
  calc
    _ ≤ ∑ i ∈ Finset.range r,
        (P06SubfieldNorm.coefficientMap ((finiteFrobenius K) ^ i) p).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i ∈ Finset.range r, d := by
      apply Finset.sum_le_sum
      intro i hi
      exact (map_totalDegree_le ((finiteFrobenius K) ^ i).toRingHom p).trans hp
    _ = r * d := by simp

end
end P06NormOrbitDescent

namespace P06ProjectiveNormBank

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair P06SlotLinearity
  P06FiniteFieldNorm P06FiniteOrbitValue P06FiniteNormBank P06BinaryNormBank
  P06CoefficientFrobenius P06FrobeniusOrbit P06NormCertificate P06BooleanRepair
  P06FieldNormBlocks P06FieldDisjointBlocks P06FieldBlockMerge P06RankedCircuit
  P06TableCircuit P06MergeCircuit P06IteratedMergeCircuit P06NormOrbitDescent
  P06SlotDescent

noncomputable section
variable {K E : Type} [Field K] [Fintype K] [CharP K 2]
  [Field E] [Fintype E] [CharP E 2]

theorem binary_embed_comp (embed : K →+* E) :
    embed.comp (baseMap K) = bitEmbed := by
  ext z
  by_cases hz : z = 0
  · simp [hz, baseMap, bitEmbed]
  · have h := binary_nonzero_eq_one z hz
    simp [h, baseMap, bitEmbed]

theorem normBlocks_sum_degree {n d : ℕ} (blocks : List (NormBlock K n))
    (hdegree : ∀ b ∈ blocks, b.poly.totalDegree ≤ d) :
    (blocks.map NormBlock.poly).sum.totalDegree ≤ d := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
      simp only [List.map_cons, List.sum_cons]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · exact hdegree b (by simp)
      · apply ih
        intro c hc
        exact hdegree c (by simp [hc])

theorem nonzero_descended_sum {n : ℕ} (embed : K →+* E) (a : E)
    (p : MvPolynomial (Fin n) K)
    (hnonzero : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (C a * map embed p) ≠ 0) :
    ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) → MvPolynomial.eval v p ≠ 0 := by
  intro v hv hp
  have hvE : ∀ i, (embed ∘ v) i = 0 ∨ (embed ∘ v) i = 1 := by
    intro i
    rcases hv i with h | h <;> simp [Function.comp_def, h]
  have h := hnonzero (embed ∘ v) hvE
  apply h
  rw [map_mul, eval_C, ← MvPolynomial.map_eval embed v p, hp, map_zero, mul_zero]

end
end P06ProjectiveNormBank

namespace P06NormPowerCircuit

open MvPolynomial P06TwoTreeCircuit P06TableCircuit P06GeometricCircuitBridge
  P06SubfieldNorm P06FieldSlotRepair P06SlotLinearity P06FiniteOrbitValue
  P06FiniteFieldNorm P06FiniteNormBank P06BinaryNormBank P06NormCertificate
  P06BooleanRepair P06FieldNormBlocks P06FieldDisjointBlocks P06FieldBlockMerge
  P06RankedCircuit P06MergeCircuit P06IteratedMergeCircuit P06NormOrbitDescent
  P06SlotDescent P06PowerRepairBinaryBridge P06OrbitBankRaw

noncomputable section
variable (K : Type) [Field K] [Fintype K] [CharP K 2]

/-- From an explicit local-table bank, a single shared K-arithmetic DAG computes
a binary-descended power repair, with the merge and binary-exponentiation costs
counted. The cost of supplying the local bank and evaluating its arbitrary ρ
inputs, and compiling K gates into F₂ gates, are separate obligations. -/
theorem norm_power_repair_from_local_bank {α κ : Type} {r n d : ℕ}
    (hK : Fintype.card K = 2 ^ r) (blocks : List (NormBlock K n))
    (hpair : PairwiseDisjoint K (blocks.map (supportedOrbitBlock K (r := r) (finiteFrobenius K))))
    (hdegree : ∀ b ∈ blocks, b.poly.totalDegree ≤ d)
    (hnonzero : ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (blocks.map NormBlock.poly).sum ≠ 0)
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ blocks, ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n)
          (fieldLocal K ((supportedOrbitBlock K (r := r) (finiteFrobenius K) b).raw)) x)
    (e : ℕ) :
    let binary := binaryCandidate (coefficientOrbitNorm (finiteFrobenius K)
      (blocks.map NormBlock.poly).sum r)
    let merged := runMerges bank (blocks.map selector)
    let circuit := appendPowerRepair merged (Sum.inr (.raw, Finset.univ))
      (Sum.inr (.repair, Finset.univ)) e
    ∃ repair : SlotPoly n,
      SlotLinear repair ∧ zeroSlotEval n repair = 0 ∧
      generatorSlotEval n repair = 1 + binary ^ e ∧ repair.totalDegree ≤ (r * e) * d ∧
      circuit.value (Nat.castRingHom (FieldSource K n)) ρ () = mapSlot K repair ∧
      circuit.size ≤ bank.size + blocks.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) +
        4 + 10 * (Nat.log 2 e + 1) := by
  let p := (blocks.map NormBlock.poly).sum
  let norm := coefficientOrbitNorm (finiteFrobenius K) p r
  let binary := binaryCandidate norm
  let merged := runMerges bank (blocks.map selector)
  let circuit := appendPowerRepair merged (Sum.inr (.raw, Finset.univ))
    (Sum.inr (.repair, Finset.univ)) e
  have hr : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    have hc := Fintype.one_lt_card (α := K)
    rw [hK, hz] at hc
    norm_num at hc
  obtain ⟨q, hlinear, hqmap, hzero, hgen, hqdegree, hsize⟩ :=
    binary_norm_repair_from_local_bank K hK blocks hpair hdegree hnonzero selector bank ρ hinit hlocals
  have hnormfixed : P06CoefficientFrobenius.coefficientMap (frobenius K 2) norm = norm := by
    change MvPolynomial.map (frobenius K 2) norm = norm
    rw [← frobenius_equiv_ringHom K]
    exact coefficientOrbitNorm_fixed (finiteFrobenius K) p r hr (finiteFrobenius_period K r hK)
  have hnormmap : mapTarget K binary = norm := fixed_polynomial_descends norm hnormfixed
  have hnormdegree : binary.totalDegree ≤ r * d := by
    have hdegmap := map_totalDegree_eq (baseMap K) (ZMod.castHom_injective K) binary
    change (mapTarget K binary).totalDegree = binary.totalDegree at hdegmap
    rw [hnormmap] at hdegmap
    rw [← hdegmap]
    exact finite_norm_degree r d p (P06ProjectiveNormBank.normBlocks_sum_degree blocks hdegree)
  have htarget : merged.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr (.raw, Finset.univ)) =
      fieldLift K (mapTarget K binary) := by
    rw [show merged.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr (.raw, Finset.univ)) =
      (fieldContext K n).embed norm from orbit_bank_raw K (finiteFrobenius K) blocks selector bank ρ hinit hlocals]
    rw [hnormmap]
    rfl
  let result : SlotPoly n := q * liftTargetPoly (geometricSeries binary e)
  have hseries : liftTargetPoly (geometricSeries binary e) =
      geometricSeries (liftTargetPoly binary) e := by
    exact map_geometricSeries
      (MvPolynomial.rename (R := ZMod 2) (Sum.inl : Fin n → SlotVars n)).toRingHom binary e
  have hident := repair_times_geometricSeries (target_add_self_eq_zero n)
    (zeroSlotEval n) (generatorSlotEval n) q (liftTargetPoly binary) binary e
    hzero hgen (generatorSlotEval_liftTargetPoly binary)
  have hlinear' : SlotLinear result := by
    simpa [result, mul_comm] using slotLinear_scale (geometricSeries binary e) hlinear
  have hzero' : zeroSlotEval n result = 0 := by
    simpa [result, hseries] using hident.1
  have hgen' : generatorSlotEval n result = 1 + binary ^ e := by
    simpa [result, hseries] using hident.2
  have hdegree' : result.totalDegree ≤ (r * e) * d := by
    by_cases he : e = 0
    · subst e
      simp [result, geometricSeries, liftTargetPoly]
    · have hepos : 1 ≤ e := by omega
      calc
        result.totalDegree ≤ q.totalDegree + (liftTargetPoly (geometricSeries binary e)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ r * d + (e - 1) * (r * d) := by
          apply Nat.add_le_add hqdegree
          exact (MvPolynomial.totalDegree_rename_le Sum.inl _).trans
            ((geometricSeries_totalDegree binary e).trans (Nat.mul_le_mul_left _ hnormdegree))
        _ = (r * e) * d := by
          have heq : 1 + (e - 1) = e := by omega
          calc
            r * d + (e - 1) * (r * d) = (1 + (e - 1)) * (r * d) := by simp [Nat.add_mul]
            _ = (r * e) * d := by rw [heq]; ac_rfl
  have hvalue : circuit.value (Nat.castRingHom (FieldSource K n)) ρ () = mapSlot K result := by
    exact appendPowerRepair_binary_value K merged _ _ e ρ binary q htarget hqmap.symm
  have hcircuitsize : circuit.size ≤ bank.size +
      blocks.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) + 4 + 10 * (Nat.log 2 e + 1) := by
    have hbound := appendPowerRepair_size merged (Sum.inr (.raw, Finset.univ))
      (Sum.inr (.repair, Finset.univ)) e
    have hmerge : merged.size =
        bank.size + blocks.length * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) := by
      simpa [merged] using runMerges_size bank (blocks.map selector)
    rw [hmerge] at hbound
    exact hbound
  exact ⟨result, hlinear', hzero', hgen', hdegree', hvalue, hcircuitsize⟩

end
end P06NormPowerCircuit

namespace P06CoefficientDescent

open MvPolynomial

variable {σ ι K E : Type} [DecidableEq σ] [Fintype ι] [DecidableEq ι]
variable [CommRing K] [CommRing E]

/-- Keep exactly the nonconstant monomials supported in one block. -/
def nonconstantPart (vars : Finset σ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.filter (fun d : σ →₀ ℕ => d ≠ 0 ∧ d.support ⊆ vars)
      (AddMonoidAlgebra.coeff p)

theorem coeff_nonconstantPart (vars : Finset σ) (p : MvPolynomial σ K)
    (d : σ →₀ ℕ) :
    coeff d (nonconstantPart vars p) =
      if d ≠ 0 ∧ d.support ⊆ vars then coeff d p else 0 := by
  change Finsupp.filter (fun a : σ →₀ ℕ => a ≠ 0 ∧ a.support ⊆ vars)
    (AddMonoidAlgebra.coeff p) d = _
  rw [Finsupp.filter_apply]
  rfl

/-- The same nonconstant monomial cannot occur in two disjoint blocks. -/
theorem disjoint_coeff_zero (vars : ι → Finset σ) (blocks : ι → MvPolynomial σ E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i d, coeff d (blocks i) ≠ 0 → d.support ⊆ vars i)
    (i j : ι) (hij : i ≠ j) (d : σ →₀ ℕ) (hd : d ≠ 0)
    (hin : d.support ⊆ vars i) : coeff d (blocks j) = 0 := by
  by_contra hnonzero
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
  exact (Finset.disjoint_left.mp (hdisjoint hij)) (hin hv) (hvars j d hnonzero hv)

/-- If a sum of disjoint-variable blocks descends coefficientwise along a ring
homomorphism, each block minus its own constant also descends coefficientwise.
The preimage is explicitly extracted from the descended polynomial. -/
theorem nonconstant_block_descends
    (embed : K →+* E) (vars : ι → Finset σ) (blocks : ι → MvPolynomial σ E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i d, coeff d (blocks i) ≠ 0 → d.support ⊆ vars i)
    (u : MvPolynomial σ K) (hu : map embed u = ∑ i, blocks i) (i : ι) :
    map embed (nonconstantPart (vars i) u) = blocks i - C (coeff 0 (blocks i)) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_map, coeff_nonconstantPart, coeff_sub, coeff_C]
  by_cases hd : d = 0
  · subst d
    simp
  · have hd' : 0 ≠ d := Ne.symm hd
    simp only [hd', if_false, sub_zero]
    by_cases hin : d.support ⊆ vars i
    · have hsum : (∑ j, coeff d (blocks j)) = coeff d (blocks i) := by
        apply Finset.sum_eq_single i
        · intro j hj hji
          exact disjoint_coeff_zero vars blocks hdisjoint hvars i j hji.symm d hd hin
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      have hcoeff := congrArg (coeff d) hu
      rw [coeff_map, coeff_sum, hsum] at hcoeff
      rw [if_pos ⟨hd, hin⟩]
      exact hcoeff
    · have hzero : coeff d (blocks i) = 0 := by
        by_contra hn
        exact hin (hvars i d hn)
      simp [hin, hzero]

/-- The extracted nonconstant blocks plus one common constant reconstruct the
entire descended polynomial, provided the coefficient map is injective. -/
theorem descended_blocks_reconstruct
    (embed : K →+* E) (hinjective : Function.Injective embed)
    (vars : ι → Finset σ) (blocks : ι → MvPolynomial σ E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i d, coeff d (blocks i) ≠ 0 → d.support ⊆ vars i)
    (u : MvPolynomial σ K) (hu : map embed u = ∑ i, blocks i) :
    (∑ i, nonconstantPart (vars i) u) + C (coeff 0 u) = u := by
  have hconstant : embed (coeff 0 u) = ∑ i, coeff 0 (blocks i) := by
    have h := congrArg (coeff 0) hu
    simpa only [coeff_map, coeff_sum] using h
  apply map_injective embed hinjective
  rw [map_add, map_sum]
  simp_rw [nonconstant_block_descends embed vars blocks hdisjoint hvars u hu]
  rw [map_C, hconstant, map_sum, Finset.sum_sub_distrib, hu]
  exact sub_add_cancel _ _

/-- Extraction never invents a monomial. -/
theorem nonconstantPart_support_subset (vars : Finset σ) (u : MvPolynomial σ K) :
    (nonconstantPart vars u).support ⊆ u.support := by
  intro d hd
  by_contra hout
  have hz : coeff d u = 0 := notMem_support_iff.mp hout
  have hn : coeff d (nonconstantPart vars u) ≠ 0 := mem_support_iff.mp hd
  apply hn
  rw [coeff_nonconstantPart]
  simp [hz]

end P06CoefficientDescent

namespace P06ProjectiveBlockDescent

open MvPolynomial P06CoefficientDescent P06NormCertificate P06FieldSlotRepair
  P06FieldDisjointBlocks P06FieldNormBlocks P06FieldSquarefree

noncomputable section
variable {ι K E : Type} [Fintype ι] [DecidableEq ι]
  [Field K] [CharP K 2] [Field E]

def descendedBlock {n : ℕ} (vars : ι → Finset (Fin n))
    (u : FieldTarget K n) (first : ι) (i : ι) : FieldTarget K n :=
  nonconstantPart (vars i) u + if i = first then C (coeff 0 u) else 0

theorem nonconstantPart_uses {n : ℕ} (vars : Finset (Fin n)) (u : FieldTarget K n) :
    FieldUsesOnly K (nonconstantPart vars u) vars := by
  intro i hi
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro mon hmon
  have hc : coeff mon (nonconstantPart vars u) ≠ 0 := MvPolynomial.mem_support_iff.mp hmon
  have hsub : mon.support ⊆ vars := by
    by_contra hn
    simp [coeff_nonconstantPart, hn] at hc
  have hi' : i ∉ mon.support := by
    intro hm
    exact hi (hsub hm)
  exact le_of_eq (Finsupp.notMem_support_iff.mp hi')

theorem descendedBlock_uses {n : ℕ} (vars : ι → Finset (Fin n))
    (u : FieldTarget K n) (first i : ι) : FieldUsesOnly K (descendedBlock vars u first i) (vars i) := by
  intro j hj
  unfold descendedBlock
  apply Nat.eq_zero_of_le_zero
  apply (MvPolynomial.degreeOf_add_le _ _ _).trans
  apply max_le
  · exact le_of_eq (nonconstantPart_uses (vars i) u j hj)
  · split_ifs <;> simp

theorem descendedBlock_degree {n : ℕ} (vars : ι → Finset (Fin n))
    (u : FieldTarget K n) (first i : ι) : (descendedBlock vars u first i).totalDegree ≤ u.totalDegree := by
  unfold descendedBlock
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact MvPolynomial.totalDegree_le_of_support_subset (nonconstantPart_support_subset (vars i) u)
  · split_ifs <;> simp

def projectiveBlock {n : ℕ} (vars : ι → Finset (Fin n))
    (u : FieldTarget K n) (first i : ι) : NormBlock K n where
  poly := descendedBlock vars u first i
  vars := vars i
  uses := descendedBlock_uses vars u first i

theorem projectiveBlocks_sum {n : ℕ} (embed : K →+* E)
    (vars : ι → Finset (Fin n)) (blocks : ι → MvPolynomial (Fin n) E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i mon, coeff mon (blocks i) ≠ 0 → mon.support ⊆ vars i)
    (u : FieldTarget K n) (hu : map embed u = ∑ i, blocks i) (first : ι) :
    (∑ i, (projectiveBlock vars u first i).poly) = u := by
  simp only [projectiveBlock, descendedBlock, Finset.sum_add_distrib]
  have hconstant : (∑ i, if i = first then (C (coeff 0 u) : FieldTarget K n) else 0) =
      C (coeff 0 u) := by
    simp
  rw [hconstant]
  exact descended_blocks_reconstruct embed (RingHom.injective embed) vars blocks hdisjoint hvars u hu

theorem projectiveBlock_maps {n : ℕ} (embed : K →+* E)
    (vars : ι → Finset (Fin n)) (blocks : ι → MvPolynomial (Fin n) E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i mon, coeff mon (blocks i) ≠ 0 → mon.support ⊆ vars i)
    (u : FieldTarget K n) (hu : map embed u = ∑ i, blocks i) (first i : ι) :
    map embed (projectiveBlock vars u first i).poly =
      (blocks i - C (coeff 0 (blocks i))) +
        if i = first then C (embed (coeff 0 u)) else 0 := by
  simp only [projectiveBlock, descendedBlock, map_add]
  rw [nonconstant_block_descends embed vars blocks hdisjoint hvars u hu i]
  by_cases h : i = first <;> simp [h]

theorem descended_sum_degree {n d : ℕ} (embed : K →+* E)
    (blocks : ι → MvPolynomial (Fin n) E) (u : FieldTarget K n)
    (hu : map embed u = ∑ i, blocks i)
    (hdegree : ∀ i, (blocks i).totalDegree ≤ d) :
    u.totalDegree ≤ d := by
  have hmap := map_totalDegree_eq embed (RingHom.injective embed) u
  rw [hu] at hmap
  rw [← hmap]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact hdegree i

theorem pairwiseSupportedBlocks {r n : ℕ}
    (f : ι → FieldSupportedBlock K r n) (indices : List ι) (hnodup : indices.Nodup)
    (hdisjoint : Pairwise (fun i j => Disjoint (f i).vars (f j).vars)) :
    PairwiseDisjoint K (indices.map f) := by
  induction indices with
  | nil => trivial
  | cons i rest ih =>
      simp only [List.map_cons, PairwiseDisjoint]
      constructor
      · intro block hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
        apply hdisjoint
        intro hij
        subst j
        exact (List.nodup_cons.mp hnodup).1 hj
      · exact ih (List.nodup_cons.mp hnodup).2

theorem projectiveList_disjoint {B r n : ℕ} (vars : Fin B → Finset (Fin n))
    (u : FieldTarget K n) (first : Fin B) (σ : K ≃+* K)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j))) :
    PairwiseDisjoint K (((List.finRange B).map (projectiveBlock vars u first)).map
      (supportedOrbitBlock K (r := r) σ)) := by
  simp only [List.map_map]
  apply pairwiseSupportedBlocks (fun i => supportedOrbitBlock K σ (projectiveBlock vars u first i))
    (List.finRange B) (List.nodup_finRange B)
  exact hdisjoint

theorem projectiveList_sum {B n : ℕ} (embed : K →+* E)
    (vars : Fin B → Finset (Fin n)) (blocks : Fin B → MvPolynomial (Fin n) E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i mon, coeff mon (blocks i) ≠ 0 → mon.support ⊆ vars i)
    (u : FieldTarget K n) (hu : map embed u = ∑ i, blocks i) (first : Fin B) :
    (((List.finRange B).map (projectiveBlock vars u first)).map NormBlock.poly).sum = u := by
  simp only [List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange B), List.toFinset_finRange]
  exact projectiveBlocks_sum embed vars blocks hdisjoint hvars u hu first

end
end P06ProjectiveBlockDescent

namespace P06ProjectivePowerCircuit

open MvPolynomial P06TwoTreeCircuit P06TableCircuit P06GeometricCircuitBridge
  P06SubfieldNorm P06FieldSlotRepair P06SlotLinearity P06FiniteOrbitValue
  P06FiniteFieldNorm P06FiniteNormBank P06BinaryNormBank P06NormCertificate
  P06BooleanRepair P06FieldNormBlocks P06FieldDisjointBlocks P06FieldBlockMerge
  P06RankedCircuit P06MergeCircuit P06IteratedMergeCircuit P06NormOrbitDescent
  P06SlotDescent P06ProjectiveBlockDescent P06ProjectiveNormBank P06NormPowerCircuit
  P06FrobeniusOrbit

noncomputable section
variable {K E : Type} [Field K] [Fintype K] [CharP K 2]
  [Field E] [Fintype E] [CharP E 2]

/-- A concrete shared K-DAG for the full E-norm repair, starting from original
E-blocks whose rescaled sum (not necessarily each block) descends to K.
The local-table bank, evaluation costs of its arbitrary ρ inputs, and conversion
from K arithmetic to an F₂ coordinate circuit are outstanding inputs. -/
theorem original_projective_power_circuit_from_bank {α κ : Type} {B r e n d : ℕ}
    (hK : Fintype.card K = 2 ^ r) (hE : Fintype.card E = 2 ^ (r * e))
    (embed : K →+* E) (a : E) (ha : a ≠ 0)
    (vars : Fin B → Finset (Fin n)) (blocks : Fin B → MvPolynomial (Fin n) E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i mon, coeff mon (blocks i) ≠ 0 → mon.support ⊆ vars i)
    (hdegree : ∀ i, (blocks i).totalDegree ≤ d)
    (u : FieldTarget K n) (hu : map embed u = ∑ i, blocks i) (first : Fin B)
    (hnonzero : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (C a * map embed u) ≠ 0)
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ (List.finRange B).map (projectiveBlock vars u first), ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n)
          (fieldLocal K ((supportedOrbitBlock K (r := r) (finiteFrobenius K) b).raw)) x) :
    let ks := (List.finRange B).map (projectiveBlock vars u first)
    let merged := runMerges bank (ks.map selector)
    let circuit := appendPowerRepair merged (Sum.inr (.raw, Finset.univ))
      (Sum.inr (.repair, Finset.univ)) e
    ∃ repair : SlotPoly n,
      SlotLinear repair ∧ zeroSlotEval n repair = 0 ∧
      MvPolynomial.map (bitEmbed (E := E)) (generatorSlotEval n repair) =
        1 + orbitProduct (P06CoefficientFrobenius.coefficientMap (frobenius E 2)).toMonoidHom
          (r * e) (C a * map embed u) ∧
      repair.totalDegree ≤ (r * e) * d ∧
      circuit.value (Nat.castRingHom (FieldSource K n)) ρ () = mapSlot K repair ∧
      circuit.size ≤ bank.size + B * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) +
        4 + 10 * (Nat.log 2 e + 1) := by
  let ks := (List.finRange B).map (projectiveBlock vars u first)
  let norm := coefficientOrbitNorm (finiteFrobenius K) u r
  let binary := binaryCandidate norm
  have hsum : (ks.map NormBlock.poly).sum = u :=
    projectiveList_sum embed vars blocks hdisjoint hvars u hu first
  have hpair : PairwiseDisjoint K (ks.map (supportedOrbitBlock K (r := r) (finiteFrobenius K))) :=
    projectiveList_disjoint vars u first (finiteFrobenius K) hdisjoint
  have hdegu : u.totalDegree ≤ d := descended_sum_degree embed blocks u hu hdegree
  have hdeg : ∀ b ∈ ks, b.poly.totalDegree ≤ d := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact (descendedBlock_degree vars u first i).trans hdegu
  have hnz : ∀ v : Fin n → K, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (ks.map NormBlock.poly).sum ≠ 0 := by
    rw [hsum]
    exact nonzero_descended_sum embed a u hnonzero
  have hcert := norm_power_repair_from_local_bank K hK ks hpair hdeg hnz
    selector bank ρ hinit hlocals e
  rw [hsum] at hcert
  obtain ⟨repair, hlinear, hzero, hgen, hdeg', hvalue, hsize⟩ := hcert
  have hr : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    have hc := Fintype.one_lt_card (α := K)
    rw [hK, hz] at hc
    norm_num at hc
  have hnormfixed : P06CoefficientFrobenius.coefficientMap (frobenius K 2) norm = norm := by
    change MvPolynomial.map (frobenius K 2) norm = norm
    rw [← frobenius_equiv_ringHom K]
    exact coefficientOrbitNorm_fixed (finiteFrobenius K) u r hr (finiteFrobenius_period K r hK)
  have hnormmap : mapTarget K binary = norm := fixed_polynomial_descends norm hnormfixed
  have hbinaryE : MvPolynomial.map (bitEmbed (E := E)) binary =
      orbitProduct (P06CoefficientFrobenius.coefficientMap (frobenius E 2)).toMonoidHom r
        (map embed u) := by
    calc
      _ = MvPolynomial.map (embed.comp (baseMap K)) binary := by rw [binary_embed_comp embed]
      _ = MvPolynomial.map embed (mapTarget K binary) := by rw [mapTarget, MvPolynomial.map_map]
      _ = MvPolynomial.map embed norm := by rw [hnormmap]
      _ = _ := norm_map embed u r
  have hEgen : MvPolynomial.map (bitEmbed (E := E)) (generatorSlotEval n repair) =
      1 + orbitProduct (P06CoefficientFrobenius.coefficientMap (frobenius E 2)).toMonoidHom
        (r * e) (C a * map embed u) := by
    rw [hgen, map_add, map_one, map_pow, hbinaryE]
    congr 1
    exact (absolute_norm_subfield r e hK hE embed u a ha).symm
  refine ⟨repair, hlinear, hzero, hEgen, hdeg', hvalue, ?_⟩
  simpa [ks] using hsize

end
end P06ProjectivePowerCircuit

namespace P06ProjectiveOriginalInput

open MvPolynomial P06FieldSlotRepair P06NormCertificate P06SubfieldNorm P06SlotLinearity
  P06FiniteOrbitValue P06FieldNormBlocks P06FieldBlockMerge P06FieldDisjointBlocks
  P06RankedCircuit P06TableCircuit P06MergeCircuit P06IteratedMergeCircuit
  P06ProjectiveBlockDescent P06ProjectivePowerCircuit P06GeometricCircuitBridge
  P06FrobeniusOrbit

noncomputable section
variable {K E : Type} [Field K] [CharP K 2] [Field E]

def rescaledBlocks {B n : ℕ} (a : E) (blocks : Fin B → MvPolynomial (Fin n) E) :
    Fin B → MvPolynomial (Fin n) E := fun i => C a⁻¹ * blocks i

theorem rescaledBlocks_support {B n : ℕ} (a : E)
    (blocks : Fin B → MvPolynomial (Fin n) E) (vars : Fin B → Finset (Fin n))
    (hvars : ∀ i mon, coeff mon (blocks i) ≠ 0 → mon.support ⊆ vars i) :
    ∀ i mon, coeff mon (rescaledBlocks a blocks i) ≠ 0 → mon.support ⊆ vars i := by
  intro i mon hcoeff
  apply hvars i mon
  intro hz
  apply hcoeff
  simp [rescaledBlocks, coeff_C_mul, hz]

theorem rescaledBlocks_degree {B n d : ℕ} (a : E)
    (blocks : Fin B → MvPolynomial (Fin n) E)
    (hdegree : ∀ i, (blocks i).totalDegree ≤ d) :
    ∀ i, ((rescaledBlocks a blocks) i).totalDegree ≤ d := by
  intro i
  calc
    _ ≤ (C a⁻¹ : MvPolynomial (Fin n) E).totalDegree + (blocks i).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = (blocks i).totalDegree := by simp
    _ ≤ d := hdegree i

theorem rescaledBlocks_sum {B n : ℕ} (embed : K →+* E) (a : E) (ha : a ≠ 0)
    (blocks : Fin B → MvPolynomial (Fin n) E) (u : FieldTarget K n)
    (hu : C a * map embed u = ∑ i, blocks i) :
    map embed u = ∑ i, rescaledBlocks a blocks i := by
  calc
    map embed u = C a⁻¹ * (C a * map embed u) := by
      rw [← mul_assoc, ← map_mul]
      simp [ha]
    _ = C a⁻¹ * (∑ i, blocks i) := by rw [hu]
    _ = ∑ i, rescaledBlocks a blocks i := by rw [Finset.mul_sum]; rfl

/-- Original, unrescaled E-block interface. The supplied local bank and
evaluation of its inputs are not accounted for in the bound. -/
theorem original_blocks_projective_power_from_bank
    [Fintype K] [Fintype E] [CharP E 2] {α κ : Type} {B r e n d : ℕ}
    (hK : Fintype.card K = 2 ^ r) (hE : Fintype.card E = 2 ^ (r * e))
    (embed : K →+* E) (a : E) (ha : a ≠ 0)
    (vars : Fin B → Finset (Fin n)) (blocks : Fin B → MvPolynomial (Fin n) E)
    (hdisjoint : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hvars : ∀ i mon, coeff mon (blocks i) ≠ 0 → mon.support ⊆ vars i)
    (hdegree : ∀ i, (blocks i).totalDegree ≤ d)
    (u : FieldTarget K n) (hu : C a * map embed u = ∑ i, blocks i)
    (hnonzero : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, blocks i) ≠ 0)
    (selector : NormBlock K n → Output × Sub r → κ)
    (bank : Table α ℕ (κ ⊕ (Output × Sub r))) (ρ : α → FieldSource K n)
    (hinit : ∀ x, bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x)
    (hlocals : ∀ b ∈ (List.finRange B).map
      (projectiveBlock vars u (firstOriginalBlock blocks hnonzero)), ∀ x,
      bank.value (Nat.castRingHom (FieldSource K n)) ρ (Sum.inl (selector b x)) =
        stateOutput (fieldContext K n)
          (fieldLocal K ((supportedOrbitBlock K (r := r) (finiteFrobenius K) b).raw)) x) :
    let ks := (List.finRange B).map (projectiveBlock vars u (firstOriginalBlock blocks hnonzero))
    let merged := runMerges bank (ks.map selector)
    let circuit := appendPowerRepair merged (Sum.inr (.raw, Finset.univ))
      (Sum.inr (.repair, Finset.univ)) e
    ∃ repair : SlotPoly n,
      SlotLinear repair ∧ zeroSlotEval n repair = 0 ∧
      MvPolynomial.map (bitEmbed (E := E)) (generatorSlotEval n repair) =
        1 + orbitProduct (P06CoefficientFrobenius.coefficientMap (frobenius E 2)).toMonoidHom
          (r * e) (∑ i, blocks i) ∧
      repair.totalDegree ≤ (r * e) * d ∧
      circuit.value (Nat.castRingHom (FieldSource K n)) ρ () = mapSlot K repair ∧
      circuit.size ≤ bank.size + B * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) +
        4 + 10 * (Nat.log 2 e + 1) := by
  have hn : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (C a * map embed u) ≠ 0 := by
    rw [hu]
    exact hnonzero
  have h := original_projective_power_circuit_from_bank hK hE embed a ha vars
    (rescaledBlocks a blocks) hdisjoint (rescaledBlocks_support a blocks vars hvars)
    (rescaledBlocks_degree a blocks hdegree) u (rescaledBlocks_sum embed a ha blocks u hu)
    (firstOriginalBlock blocks hnonzero) hn selector bank ρ hinit hlocals
  rw [hu] at h
  exact h

end
end P06ProjectiveOriginalInput

namespace P06LocalBlockCircuit

open MvPolynomial P06TwoTreeCircuit P06SubfieldNorm P06FieldSlotRepair
  P06FieldBlockMerge P06FieldNormBlocks

variable (K : Type) [Field K] [CharP K 2]

/-- Division-free formula syntax used only as a constructive circuit builder. -/
inductive Expr (σ C : Type) where
  | input : σ → Expr σ C
  | constant : C → Expr σ C
  | add : Expr σ C → Expr σ C → Expr σ C
  | mul : Expr σ C → Expr σ C → Expr σ C
  deriving Inhabited

namespace Expr

def eval {σ C R : Type} [Semiring C] [Semiring R]
    (coeff : C →+* R) (ρ : σ → R) : Expr σ C → R
  | .input i => ρ i
  | .constant c => coeff c
  | .add a b => eval coeff ρ a + eval coeff ρ b
  | .mul a b => eval coeff ρ a * eval coeff ρ b

def nodeCount {σ C : Type} : Expr σ C → ℕ
  | .input _ | .constant _ => 1
  | .add a b | .mul a b => a.nodeCount + b.nodeCount + 1

/-- Postfix compilation of a formula to a topologically ordered division-free DAG. -/
def compile {σ C : Type} : Expr σ C → FiniteDAG σ C
  | .input i => ⟨1, .snoc .nil (.input i), ⟨0, by omega⟩⟩
  | .constant c => ⟨1, .snoc .nil (.constant c), ⟨0, by omega⟩⟩
  | .add a b =>
      let ca := compile a
      let cb := compile b
      ⟨ca.size + cb.size + 1,
        .snoc (OrderedProgram.append ca.nodes cb.nodes)
          (.add (Fin.castAdd cb.size ca.output) (Fin.natAdd ca.size cb.output)),
        Fin.last (ca.size + cb.size)⟩
  | .mul a b =>
      let ca := compile a
      let cb := compile b
      ⟨ca.size + cb.size + 1,
        .snoc (OrderedProgram.append ca.nodes cb.nodes)
          (.mul (Fin.castAdd cb.size ca.output) (Fin.natAdd ca.size cb.output)),
        Fin.last (ca.size + cb.size)⟩

theorem compile_nodeCount {σ C : Type} (e : Expr σ C) :
    e.compile.size = e.nodeCount := by
  induction e with
  | input _ => rfl
  | constant _ => rfl
  | add a b ha hb => simp [compile, nodeCount, ha, hb]
  | mul a b ha hb => simp [compile, nodeCount, ha, hb]

theorem compile_eval {σ C R : Type} [CommSemiring C] [CommSemiring R]
    (e : Expr σ C) (coeff : C →+* R) (ρ : σ → R) :
    e.compile.eval coeff ρ = e.eval coeff ρ := by
  induction e with
  | input i =>
      change Fin.lastCases (ρ i) Fin.elim0 0 = ρ i
      rw [show (0 : Fin 1) = Fin.last 0 by apply Fin.ext; rfl]
      exact Fin.lastCases_last
  | constant c =>
      change Fin.lastCases (coeff c) Fin.elim0 0 = coeff c
      rw [show (0 : Fin 1) = Fin.last 0 by apply Fin.ext; rfl]
      exact Fin.lastCases_last
  | add a b ha hb =>
      let ca := a.compile
      let cb := b.compile
      change OrderedProgram.run
        (.snoc (OrderedProgram.append ca.nodes cb.nodes)
          (.add (Fin.castAdd cb.size ca.output) (Fin.natAdd ca.size cb.output)))
        coeff ρ (Fin.last (ca.size + cb.size)) = _
      simp only [OrderedProgram.run, Fin.lastCases_last]
      rw [OrderedProgram.run_append_prefix, OrderedProgram.run_append]
      have hca : ca.nodes.run coeff ρ ca.output = a.eval coeff ρ := by
        simpa [FiniteDAG.eval, FiniteDAG.evalAt, ca] using ha
      have hcb : cb.nodes.run coeff ρ cb.output = b.eval coeff ρ := by
        simpa [FiniteDAG.eval, FiniteDAG.evalAt, cb] using hb
      rw [hca, hcb]
      simp [Expr.eval]
  | mul a b ha hb =>
      let ca := a.compile
      let cb := b.compile
      change OrderedProgram.run
        (.snoc (OrderedProgram.append ca.nodes cb.nodes)
          (.mul (Fin.castAdd cb.size ca.output) (Fin.natAdd ca.size cb.output)))
        coeff ρ (Fin.last (ca.size + cb.size)) = _
      simp only [OrderedProgram.run, Fin.lastCases_last]
      rw [OrderedProgram.run_append_prefix, OrderedProgram.run_append]
      have hca : ca.nodes.run coeff ρ ca.output = a.eval coeff ρ := by
        simpa [FiniteDAG.eval, FiniteDAG.evalAt, ca] using ha
      have hcb : cb.nodes.run coeff ρ cb.output = b.eval coeff ρ := by
        simpa [FiniteDAG.eval, FiniteDAG.evalAt, cb] using hb
      rw [hca, hcb]
      simp [Expr.eval]

end Expr

namespace Expr

def foldAdd {σ C : Type} [Semiring C] : List (Expr σ C) → Expr σ C
  | [] => .constant 0
  | e :: es => .add e (foldAdd es)

def foldMul {σ C : Type} [Semiring C] : List (Expr σ C) → Expr σ C
  | [] => .constant 1
  | e :: es => .mul e (foldMul es)

def pow {σ C : Type} [Semiring C] (e : Expr σ C) : ℕ → Expr σ C
  | 0 => .constant 1
  | n + 1 => .mul e (pow e n)

noncomputable def monomial {σ C : Type} [Semiring C] [Fintype σ] [DecidableEq σ]
    (e : σ →₀ ℕ) : Expr σ C :=
  foldMul ((Finset.univ.toList.map fun i => pow (.input i) (e i)))

noncomputable def polynomial {σ C : Type} [Fintype σ] [DecidableEq σ]
    [CommSemiring C] (p : MvPolynomial σ C) : Expr σ C :=
  foldAdd (p.support.toList.map fun e =>
    .mul (.constant (MvPolynomial.coeff e p)) (monomial e))

theorem nodeCount_foldAdd {σ C : Type} [Semiring C] (es : List (Expr σ C)) :
    nodeCount (foldAdd es) = es.length + (es.map nodeCount).sum + 1 := by
  induction es with
  | nil => simp [foldAdd, nodeCount]
  | cons e es ih => simp [foldAdd, nodeCount, ih]; omega

theorem nodeCount_foldMul {σ C : Type} [Semiring C] (es : List (Expr σ C)) :
    nodeCount (foldMul es) = es.length + (es.map nodeCount).sum + 1 := by
  induction es with
  | nil => simp [foldMul, nodeCount]
  | cons e es ih => simp [foldMul, nodeCount, ih]; omega

theorem nodeCount_pow {σ C : Type} [Semiring C] (e : Expr σ C) (n : ℕ) :
    nodeCount (pow e n) = n * (nodeCount e + 1) + 1 := by
  induction n with
  | zero => simp [pow, nodeCount]
  | succ n ih =>
      simp only [pow, nodeCount, ih, Nat.succ_mul]
      omega

theorem nodeCount_monomial_bound {σ C : Type} [Semiring C]
    [Fintype σ] [DecidableEq σ] (e : σ →₀ ℕ) :
    nodeCount (monomial (C := C) e) ≤ 2 * (e.sum fun _ v => v) +
      2 * Fintype.card σ + 1 := by
  classical
  rw [monomial, nodeCount_foldMul]
  have hsum :
      (Finset.univ.toList.map fun i => nodeCount (pow (C := C) (.input i) (e i))).sum =
        2 * (e.sum fun _ v => v) + Fintype.card σ := by
    rw [Finset.sum_map_toList]
    calc
      (∑ i : σ, nodeCount (pow (C := C) (.input i) (e i))) =
          ∑ i : σ, (2 * e i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [nodeCount_pow, nodeCount]
        ring
      _ = 2 * (e.sum fun _ v => v) + Fintype.card σ := by
        have hf := Finsupp.sum_fintype e (fun _ v => v) (by intro i; rfl)
        calc
          _ = 2 * (∑ i : σ, e i) + Fintype.card σ := by
            rw [Finset.sum_add_distrib]
            simp [Finset.mul_sum]
          _ = 2 * (e.sum fun _ v => v) + Fintype.card σ := by rw [← hf]
  simp only [List.length_map, Finset.length_toList, List.map_map, Function.comp_def]
  rw [hsum]
  simp
  omega

theorem polynomial_nodeCount_bound {σ C : Type} [CommSemiring C]
    [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ C) :
    nodeCount (polynomial p) ≤ p.support.card *
      (2 * p.totalDegree + 2 * Fintype.card σ + 4) + 1 := by
  classical
  rw [polynomial, nodeCount_foldAdd]
  simp only [List.length_map, Finset.length_toList, List.map_map, Function.comp_def]
  have hterms :
      (p.support.toList.map fun e =>
        nodeCount (.mul (.constant (MvPolynomial.coeff e p)) (monomial e))).sum ≤
        p.support.card * (2 * p.totalDegree + 2 * Fintype.card σ + 3) := by
    rw [Finset.sum_map_toList]
    calc
      (∑ e ∈ p.support,
          nodeCount (.mul (.constant (MvPolynomial.coeff e p)) (monomial e))) ≤
          ∑ e ∈ p.support, (2 * p.totalDegree + 2 * Fintype.card σ + 3) := by
        apply Finset.sum_le_sum
        intro e he
        have hdeg := MvPolynomial.le_totalDegree he
        have hmono := nodeCount_monomial_bound (C := C) e
        simp only [nodeCount] at *
        omega
      _ = p.support.card * (2 * p.totalDegree + 2 * Fintype.card σ + 3) := by simp
  calc
    _ ≤ p.support.card +
        p.support.card * (2 * p.totalDegree + 2 * Fintype.card σ + 3) + 1 := by
      omega
    _ = p.support.card *
        (2 * p.totalDegree + 2 * Fintype.card σ + 4) + 1 := by ring

theorem eval_foldAdd {σ C R : Type} [Semiring C] [Semiring R]
    (coeff : C →+* R) (ρ : σ → R) (es : List (Expr σ C)) :
    eval coeff ρ (foldAdd es) = (es.map (eval coeff ρ)).sum := by
  induction es with
  | nil => simp [foldAdd, eval]
  | cons e es ih => simp [foldAdd, eval, ih]

theorem eval_foldMul {σ C R : Type} [Semiring C] [Semiring R]
    (coeff : C →+* R) (ρ : σ → R) (es : List (Expr σ C)) :
    eval coeff ρ (foldMul es) = (es.map (eval coeff ρ)).prod := by
  induction es with
  | nil => simp [foldMul, eval]
  | cons e es ih => simp [foldMul, eval, ih]

theorem eval_pow {σ C R : Type} [Semiring C] [CommSemiring R]
    (coeff : C →+* R) (ρ : σ → R) (e : Expr σ C) (n : ℕ) :
    eval coeff ρ (pow e n) = eval coeff ρ e ^ n := by
  induction n with
  | zero => simp [pow, eval]
  | succ n ih =>
      simp only [pow, eval, ih]
      rw [pow_succ]
      exact mul_comm _ _

theorem monomial_eval {σ C : Type} [CommSemiring C] [Fintype σ] [DecidableEq σ]
    (e : σ →₀ ℕ) :
    eval (MvPolynomial.C : C →+* MvPolynomial σ C)
      (MvPolynomial.X : σ → MvPolynomial σ C) (monomial e) =
      MvPolynomial.monomial e (1 : C) := by
  classical
  calc
    eval (MvPolynomial.C : C →+* MvPolynomial σ C)
        (MvPolynomial.X : σ → MvPolynomial σ C) (monomial e) =
        ∏ i ∈ Finset.univ, MvPolynomial.X i ^ e i := by
      rw [monomial, eval_foldMul]
      simp only [List.map_map, Function.comp_def]
      rw [Finset.prod_map_toList]
      apply Finset.prod_congr rfl
      intro i hi
      simp [eval_pow, Expr.eval]
    _ = MvPolynomial.monomial e (1 : C) := by
      symm
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem polynomial_eval {σ C : Type} [CommSemiring C] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ C) :
    eval (MvPolynomial.C : C →+* MvPolynomial σ C)
      (MvPolynomial.X : σ → MvPolynomial σ C) (polynomial p) = p := by
  classical
  rw [polynomial, eval_foldAdd]
  simp only [List.map_map, Function.comp_def, eval, monomial_eval]
  rw [Finset.sum_map_toList]
  have hs : (∑ e ∈ p.support,
      MvPolynomial.C (MvPolynomial.coeff e p) *
        MvPolynomial.monomial e (1 : C)) = p := by
    calc
      _ = ∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p) := by
        apply Finset.sum_congr rfl
        intro e he
        simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      _ = p := p.as_sum.symm
  simpa using hs

end Expr

open P06TwoTreeCircuit P06SubfieldNorm P06FieldSlotRepair
  P06FieldNormExpansion P06FieldNormBlocks P06RankedConvolution
  P06RankedCircuit P06MergeCircuit P06IteratedMergeCircuit P06TableCircuit MvPolynomial

namespace Expr

end Expr

namespace Expr

end Expr

instance : Fintype LocalComponent where
  elems := {LocalComponent.orbitFactor, LocalComponent.multilinear, LocalComponent.repair}
  complete := by intro x; cases x <;> simp

namespace Expr

/-- Replace every coefficient-field constant by a circuit input. -/
def constantsAsInputs {σ : Type} (K : Type) : Expr σ K → Expr (σ ⊕ K) ℕ
  | .input i => .input (.inl i)
  | .constant c => .input (.inr c)
  | .add a b => .add (constantsAsInputs K a) (constantsAsInputs K b)
  | .mul a b => .mul (constantsAsInputs K a) (constantsAsInputs K b)

theorem nodeCount_constantsAsInputs {σ : Type} (K : Type) (e : Expr σ K) :
    (constantsAsInputs K e).nodeCount = e.nodeCount := by
  induction e with
  | input _ => rfl
  | constant _ => rfl
  | add a b ha hb => simp [constantsAsInputs, nodeCount, ha, hb]
  | mul a b ha hb => simp [constantsAsInputs, nodeCount, ha, hb]

theorem eval_constantsAsInputs {K R σ : Type} [CommSemiring K] [CommSemiring R]
    (e : Expr σ K) (ρ : σ ⊕ K → R) (coeff : K →+* R)
    (hconst : ∀ c, ρ (.inr c) = coeff c) :
    eval (Nat.castRingHom R) ρ (constantsAsInputs K e) =
      eval coeff (fun i => ρ (.inl i)) e := by
  induction e with
  | input i => rfl
  | constant c => exact hconst c
  | add a b ha hb =>
      simp only [constantsAsInputs, eval]
      rw [ha, hb]
  | mul a b ha hb =>
      simp only [constantsAsInputs, eval]
      rw [ha, hb]

end Expr

noncomputable def localCanonicalInput (K : Type) [Field K] {n : ℕ} :
    SlotVars n ⊕ K → FieldSource K n
  | .inl v => MvPolynomial.X v
  | .inr c => MvPolynomial.C c

@[simp] theorem localCanonicalInput_variable (K : Type) [Field K] {n : ℕ}
    (v : SlotVars n) :
    localCanonicalInput K (.inl v) = MvPolynomial.X v := rfl

@[simp] theorem localCanonicalInput_constant (K : Type) [Field K] {n : ℕ}
    (c : K) :
    localCanonicalInput K (n := n) (Sum.inr c : SlotVars n ⊕ K) =
      (MvPolynomial.C c : FieldSource K n) := rfl

noncomputable def inputizedPolynomialDAG (K : Type) [Field K] [CharP K 2]
    {n : ℕ} (p : FieldSource K n) :
    FiniteDAG (SlotVars n ⊕ K) ℕ :=
  (Expr.constantsAsInputs K (Expr.polynomial p)).compile

theorem inputizedPolynomialDAG_size (K : Type) [Field K] [CharP K 2]
    {n : ℕ} (p : FieldSource K n) :
    (inputizedPolynomialDAG K p).size = (Expr.polynomial p).nodeCount := by
  simp [inputizedPolynomialDAG, Expr.compile_nodeCount,
    Expr.nodeCount_constantsAsInputs]
theorem inputizedPolynomialDAG_eval (K : Type) [Field K] [CharP K 2]
    {n : ℕ} (p : FieldSource K n) :
    (inputizedPolynomialDAG K p).eval
      (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K) = p := by
  rw [inputizedPolynomialDAG, Expr.compile_eval]
  have hconst : ∀ c : K,
      localCanonicalInput K (.inr c) =
        (MvPolynomial.C : K →+* FieldSource K n) c := by
    intro c
    rfl
  rw [Expr.eval_constantsAsInputs (e := Expr.polynomial p)
    (ρ := localCanonicalInput K)
    (coeff := MvPolynomial.C) hconst]
  exact Expr.polynomial_eval (σ := SlotVars n) (C := K) p

noncomputable def localBankCircuitFamily {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) :
    Fin (Fintype.card (LocalBankKey B r)) →
      FiniteDAG (SlotVars n ⊕ K) ℕ :=
  fun i => inputizedPolynomialDAG K
    (localBankPolynomial K σ blocks (localBankKeyEquiv B r i))

noncomputable def localBankTable {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) :
    P06TableCircuit.Table (SlotVars n ⊕ K) ℕ (LocalBankKey B r) :=
  let packed := packFamily (Fintype.card (LocalBankKey B r))
    (localBankCircuitFamily K σ blocks)
  { size := packed.size
    program := packed.nodes
    output := fun x => packed.output ((localBankKeyEquiv B r).symm x) }

theorem localBankTable_size {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) :
    (localBankTable (r := r) K σ blocks).size =
      familyNodeCount (Fintype.card (LocalBankKey B r))
        (localBankCircuitFamily K σ blocks) := by
  simp [localBankTable, packFamily_size]

theorem localBankCircuitFamily_size {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n)
    (i : Fin (Fintype.card (LocalBankKey B r))) :
    (localBankCircuitFamily K σ blocks i).size =
      (Expr.polynomial
        (localBankPolynomial K σ blocks (localBankKeyEquiv B r i))).nodeCount := by
  simp [localBankCircuitFamily, inputizedPolynomialDAG_size]

def expressionFamilyNodeCount {σ C : Type} :
    (m : ℕ) → (Fin m → Expr σ C) → ℕ
  | 0, _ => 0
  | m + 1, family =>
      expressionFamilyNodeCount m (fun i => family i.castSucc) +
        (family (Fin.last m)).nodeCount

theorem familyNodeCount_eq_expressionFamilyNodeCount {τ C σ D : Type} (m : ℕ)
    (family : Fin m → FiniteDAG τ C) (expressions : Fin m → Expr σ D)
    (hsize : ∀ i, (family i).size = (expressions i).nodeCount) :
    familyNodeCount m family = expressionFamilyNodeCount m expressions := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change familyNodeCount m (fun i => family i.castSucc) +
          (family (Fin.last m)).size =
        expressionFamilyNodeCount m (fun i => expressions i.castSucc) +
          (expressions (Fin.last m)).nodeCount
      rw [ih _ _ (by intro i; exact hsize i.castSucc)]
      rw [hsize (Fin.last m)]

theorem localBankTable_size_explicit {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) :
    (localBankTable (r := r) K σ blocks).size =
      expressionFamilyNodeCount (Fintype.card (LocalBankKey B r))
        (fun i => Expr.polynomial (σ := SlotVars n) (C := K)
          (localBankPolynomial K σ blocks (localBankKeyEquiv B r i))) := by
  rw [localBankTable_size]
  let expressions : Fin (Fintype.card (LocalBankKey B r)) → Expr (SlotVars n) K :=
    fun i => Expr.polynomial (σ := SlotVars n) (C := K)
      (localBankPolynomial K σ blocks (localBankKeyEquiv B r i))
  exact familyNodeCount_eq_expressionFamilyNodeCount
    (τ := SlotVars n ⊕ K) (C := ℕ) (σ := SlotVars n) (D := K)
    (Fintype.card (LocalBankKey B r)) (localBankCircuitFamily K σ blocks)
    expressions (by
      intro i
      simpa [expressions] using localBankCircuitFamily_size (r := r) K σ blocks i)

theorem localBankTable_value {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) (x : LocalBankKey B r) :
    (localBankTable (r := r) K σ blocks).value
      (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K) x =
      localBankPolynomial K σ blocks x := by
  simp only [P06TableCircuit.Table.value, localBankTable]
  calc
    _ = OrderedProgram.run
        (packFamily (Fintype.card (LocalBankKey B r))
          (localBankCircuitFamily K σ blocks)).nodes
        (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K)
        ((packFamily (Fintype.card (LocalBankKey B r))
          (localBankCircuitFamily K σ blocks)).output
          ((localBankKeyEquiv B r).symm x)) := by
      rfl
    _ = _ := packFamily_eval (Fintype.card (LocalBankKey B r))
        (localBankCircuitFamily K σ blocks)
        (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K)
        ((localBankKeyEquiv B r).symm x)
    _ = localBankPolynomial K σ blocks x := by
      simpa [localBankCircuitFamily, localBankKeyEquiv] using
        (inputizedPolynomialDAG_eval K
          (localBankPolynomial K σ blocks x))

theorem localBankTable_initial {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) (x : P06MergeCircuit.Output ×
      P06RankedCircuit.Sub r) :
    (localBankTable (r := r) K σ blocks).value
      (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K) (.inr x) =
      stateOutput (fieldContext K n) (fieldInitial K r n) x := by
  rw [localBankTable_value]
  rfl

theorem localBankTable_local {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) (i : Fin B)
    (x : P06MergeCircuit.Output × P06RankedCircuit.Sub r) :
    (localBankTable (r := r) K σ blocks).value
      (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K) (.inl (.some i, x)) =
      stateOutput (fieldContext K n)
        (fieldLocal K (fun s => localOrbitProduct K σ (blocks i) s)) x := by
  rw [localBankTable_value]
  cases x with
  | mk out s =>
    cases out <;>
      simp [localBankPolynomial, localOutputPolynomial, localComponentOfOutput,
        localOrbitProduct, stateOutput, fieldContext, fieldLocal, fieldLift]

theorem localBankTable_local_block {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) (i : Fin B)
    (b : NormBlock K n) (hb : b.poly = blocks i)
    (x : P06MergeCircuit.Output × P06RankedCircuit.Sub r) :
    (localBankTable (r := r) K σ blocks).value
      (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K) (.inl (.some i, x)) =
      stateOutput (fieldContext K n)
        (fieldLocal K ((supportedOrbitBlock K σ b).raw)) x := by
  rw [localBankTable_local]
  simp [supportedOrbitBlock, localOrbitProduct, hb]

def localBankSelector {B r n : ℕ}
    (position : NormBlock K n → Option (Fin B)) :
    NormBlock K n → P06MergeCircuit.Output × P06RankedCircuit.Sub r →
      (Option (Fin B) × (P06MergeCircuit.Output × P06RankedCircuit.Sub r)) :=
  fun b x => (position b, x)

theorem localBankTable_hlocals {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n)
    (members : List (NormBlock K n))
    (position : NormBlock K n → Option (Fin B))
    (hposition : ∀ b ∈ members, ∃ i, position b = some i ∧ b.poly = blocks i) :
    ∀ b ∈ members, ∀ x,
      (localBankTable (r := r) K σ blocks).value
        (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K)
        (Sum.inl (localBankSelector K (r := r) position b x)) =
      stateOutput (fieldContext K n)
        (fieldLocal K ((supportedOrbitBlock K σ b).raw)) x := by
  intro b hb x
  obtain ⟨i, hpos, hpoly⟩ := hposition b hb
  simpa [localBankSelector, hpos] using
    (localBankTable_local_block K σ blocks i b hpoly x)

end P06LocalBlockCircuit

namespace P06ProjectiveCoordinateRoot

open MvPolynomial Module P06TwoTreeCircuit P06SubfieldNormCircuit P06SubfieldNorm
  P06ProjectiveOriginalInput P06ProjectiveBlockDescent P06FieldSlotRepair
  P06LocalBlockCircuit P06NormCertificate P06SlotLinearity P06FiniteOrbitValue
  P06FieldNormBlocks P06RankedCircuit P06TableCircuit P06MergeCircuit
  P06IteratedMergeCircuit P06GeometricCircuitBridge P06FrobeniusOrbit

noncomputable section
variable {K E : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
  {b n r m d : ℕ}

omit [CharP E 2] in
/-- One evaluation of the supplied DAG at zero gives its constant. -/
theorem atZero {σ : Type} (p : FiniteDAG σ E) :
    p.eval (RingHom.id E) 0 = coeff 0 (poly p) := by
  have aux {k : ℕ} (q : OrderedProgram σ E k) (j : Fin k) :
      q.run (RingHom.id E) 0 j = constantCoeff (q.run C X j) := by
    induction q with
    | nil => exact Fin.elim0 j
    | snoc q op ih =>
      induction j using Fin.lastCases with
      | cast j => simp only [OrderedProgram.run, Fin.lastCases_castSucc, ih]
      | last => cases op <;> simp [OrderedProgram.run, ih]
  exact aux p.nodes p.output

omit [CharP E 2] in
theorem affine_poly {σ : Type} (p : FiniteDAG σ E) (c k : E) :
    poly (affine p c k) = C c * poly p + C k := by
  simp only [poly, affine, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
    Fin.lastCases_last, Fin.lastCases_castSucc]

omit [CharP E 2] in
theorem adjusted_poly (a : E) (ha : a ≠ 0) (p : Fin b → FiniteDAG (Fin n) E)
    (vars : Fin b → Finset (Fin n)) (hd : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hv : ∀ i z, coeff z (poly (p i)) ≠ 0 → z.support ⊆ vars i)
    (u : FieldTarget K n) (hu : C a * map (algebraMap K E) u = ∑ i, poly (p i))
    (first i : Fin b) :
    poly (adjusted a p first i) = map (algebraMap K E) (projectiveBlock vars u first i).poly := by
  let blocks := fun i => poly (p i)
  have hs := rescaledBlocks_sum (algebraMap K E) a ha blocks u hu
  have hc := congrArg (coeff 0) hs
  rw [coeff_map, coeff_sum] at hc
  rw [projectiveBlock_maps (algebraMap K E) vars (rescaledBlocks a blocks) hd
    (rescaledBlocks_support a blocks vars hv) u hs first i, hc]
  simp only [adjusted, affine_poly, atZero, rescaledBlocks, blocks, coeff_C_mul, map_add,
    map_neg, sub_eq_add_neg, add_assoc]
  split <;> simp

omit [CharP K 2] [CharP E 2] in
/-- Extract the witness from ordinary coefficient membership, never from point values. -/
theorem descentWitness (a : E) (ha : a ≠ 0) (q : FieldTarget E n)
    (h : ∀ z, ∃ c : K, coeff z (C a⁻¹ * q) = algebraMap K E c) :
    ∃ u : FieldTarget K n, C a * map (algebraMap K E) u = q := by
  choose c hc using h
  let w := C a⁻¹ * q
  refine ⟨∑ z ∈ w.support, monomial z (c z), ?_⟩
  rw [map_sum]
  simp_rw [map_monomial, ← hc]
  rw [← w.as_sum]
  simp [w, ← mul_assoc, ← map_mul, ha]

/-- Replace polynomial variables by input gates, and every coefficient input
    by a literal gate. No free polynomial-valued inputs remain. -/
def lower : {k : ℕ} → OrderedProgram (SlotVars n ⊕ K) ℕ k → OrderedProgram (SlotVars n) K k
  | _, .nil => .nil
  | _, .snoc p op => .snoc (lower p) (match op with
    | .input (.inl x) => .input x
    | .input (.inr c) => .constant c
    | .constant a => .constant a
    | .wire a => .wire a
    | .add a b => .add a b
    | .mul a b => .mul a b)

omit [CharP K 2] in
theorem lower_run {k : ℕ} (p : OrderedProgram (SlotVars n ⊕ K) ℕ k) (j : Fin k) :
    (lower p).run C X j = p.run (Nat.castRingHom (FieldSource K n)) (localCanonicalInput K) j := by
  induction p with
  | nil => exact Fin.elim0 j
  | snoc p op ih =>
    induction j using Fin.lastCases with
    | cast j => cases op <;> simp [lower, OrderedProgram.run, ih]
    | last =>
      cases op with
      | input x => cases x <;> simp [lower, OrderedProgram.run]
      | _ => simp [lower, OrderedProgram.run, ih]

section Translate

variable [Finite E] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
  (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin m) (ZMod 2) E)
  {σ : Type}

omit [CharP K 2] [CharP E 2] in
theorem compiled_spec (p : FiniteDAG σ E) (q : MvPolynomial σ K)
    (h : poly p = map (algebraMap K E) q) :
    poly (compiled A B p) = q ∧
    work A B p ≤ workBudget m (finrank K E) p.size ∧
    (compiled A B p).size ≤ gates (finrank K E) p.size := by
  have hc (z : σ →₀ ℕ) : ∃ x : K, coeff z (p.nodes.run C X p.output) = algebraMap K E x := by
    refine ⟨coeff z q, ?_⟩
    change coeff z (poly p) = _
    rw [h, coeff_map]
  obtain ⟨hv, hw, _⟩ := finite_coordinate_descent A B p.nodes p.output hc
  refine ⟨MvPolynomial.map_injective _ (algebraMap K E).injective (hv.trans h),
    hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (literalCount_le p.nodes)) _), ?_⟩
  let D := (normalizedSystem K E).val
  let one : Fin (finrank K E) := ⟨0, Module.finrank_pos⟩
  change (compileWords A B D one (mapLiterals B.equivFun p.nodes)).size ≤ _
  rw [compileWords_eq A B D one (normalizedSystem K E).property,
    show mapLiterals B.equivFun.symm (mapLiterals B.equivFun p.nodes) = p.nodes from
      literal_roundtrip B.equivFun.toEquiv p.nodes]
  exact scalarCoordinateInputs_size _ _ _ _

end Translate

def localCost [Fintype K] (r : ℕ) (blocks : Fin b → FieldTarget K n) : ℕ :=
  expressionFamilyNodeCount (Fintype.card (LocalBankKey b r)) fun i =>
    Expr.polynomial (localBankPolynomial K (finiteFrobenius K) blocks (localBankKeyEquiv b r i))

theorem localCost_le [Fintype K] (r : ℕ) (blocks : Fin b → FieldTarget K n) :
    localCost r blocks ≤ localBudget r blocks := by
  have aux (k : ℕ) (f : Fin k → FieldSource K n) :
      expressionFamilyNodeCount k (fun i => Expr.polynomial (f i)) ≤
        ∑ i, ((f i).support.card *
          (2 * (f i).totalDegree + 2 * Fintype.card (SlotVars n) + 4) + 1) := by
    induction k with
    | zero => simp [expressionFamilyNodeCount]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, expressionFamilyNodeCount]
      exact Nat.add_le_add (ih (fun i => f i.castSucc))
        (Expr.polynomial_nodeCount_bound (f (Fin.last k)))
  exact aux _ (fun i => localBankPolynomial K (finiteFrobenius K) blocks (localBankKeyEquiv b r i))

/-- Construct the bank from the computed block polynomials. Selection tolerates
    repeated blocks; the entire table, including initial states, is charged. -/
theorem assembled [Fintype K] [Fintype E] {e : ℕ}
    (hK : Fintype.card K = 2 ^ r) (hE : Fintype.card E = 2 ^ (r * e))
    (a : E) (ha : a ≠ 0) (p : Fin b → FiniteDAG (Fin n) E)
    (vars : Fin b → Finset (Fin n)) (hd : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hv : ∀ i z, coeff z (poly (p i)) ≠ 0 → z.support ⊆ vars i)
    (hdeg : ∀ i, (poly (p i)).totalDegree ≤ d)
    (u : FieldTarget K n) (hu : C a * map (algebraMap K E) u = ∑ i, poly (p i))
    (hn : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, poly (p i)) ≠ 0)
    (blocks : Fin b → FieldTarget K n)
    (hb : ∀ i, blocks i = (projectiveBlock vars u
      (firstOriginalBlock (fun j => poly (p j)) hn) i).poly) :
    ∃ (repair : SlotPoly n) (dag : FiniteDAG (SlotVars n) K),
      certificate (r * e) d (∑ i, poly (p i)) repair ∧
      poly dag = mapSlot K repair ∧ dag.size ≤ mergeBudget b r e (localBudget r blocks) := by
  classical
  let first := firstOriginalBlock (fun j => poly (p j)) hn
  let ks := (List.finRange b).map (projectiveBlock vars u first)
  let pos := fun x : NormBlock K n =>
    if h : ∃ i, x.poly = blocks i then some h.choose else none
  have hp : ∀ x ∈ ks, ∃ i, pos x = some i ∧ x.poly = blocks i := by
    intro x hx
    have hh : ∃ i, x.poly = blocks i := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨i, (hb i).symm⟩
    exact ⟨hh.choose, dif_pos hh, hh.choose_spec⟩
  let bank := localBankTable (r := r) K (finiteFrobenius K) blocks
  let sel := localBankSelector (r := r) K pos
  let merged := runMerges bank (ks.map sel)
  let c := appendPowerRepair merged (Sum.inr (.raw, Finset.univ)) (Sum.inr (.repair, Finset.univ)) e
  obtain ⟨repair, hl, hz, hg, hdegree, hval, hsize⟩ :=
    original_blocks_projective_power_from_bank hK hE (algebraMap K E) a ha vars
      (fun i => poly (p i)) hd hv hdeg u hu hn sel bank (localCanonicalInput K)
      (localBankTable_initial K _ blocks) (localBankTable_hlocals K _ blocks ks pos hp)
  refine ⟨repair, ⟨c.size, lower c.program, c.output ()⟩, ⟨hl, hz, hg, hdegree⟩,
    (lower_run c.program (c.output ())).trans hval, ?_⟩
  have cost : bank.size = localCost r blocks := localBankTable_size_explicit K _ blocks
  rw [cost] at hsize
  exact hsize.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (localCost_le r blocks) _) _) _)

theorem payload_le {σ F : Type} (width : ℕ) (p : FiniteDAG σ F) :
    payload width p ≤ p.size * width :=
  Nat.mul_le_mul_right _ (literalCount_le p.nodes)

theorem gates_mono (e : ℕ) {s t : ℕ} (h : s ≤ t) : gates e s ≤ gates e t :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h)

theorem workBudget_mono (m e : ℕ) {s t : ℕ} (h : s ≤ t) :
    workBudget m e s ≤ workBudget m e t :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (gates_mono _ h)

variable [Fintype E] [Fintype K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
  [IsScalarTower (ZMod 2) K E]

/-- A binary DAG for the repair from E DAGs, with no supplied K circuit, local
    table, selector, or polynomial-valued inputs. `work` counts closed literal
    conversion circuits and target programs. The K bank is compiled from the
    full coefficient expansions, not by an asserted efficient coefficient oracle.
    Payloads include the scalar, original and adjusted literals, both tables at
    each descent, and all intermediate and final circuit literals. They exclude
    tags and addresses. These are circuit/representation bounds, not running
    time for basis discovery, inversion or expanding succinct polynomials. -/
theorem projective_coordinate_root
    (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin m) (ZMod 2) E)
    (a : E) (ha : a ≠ 0) (p : Fin b → FiniteDAG (Fin n) E)
    (vars : Fin b → Finset (Fin n)) (hd : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hv : ∀ i z, coeff z (poly (p i)) ≠ 0 → z.support ⊆ vars i)
    (hdeg : ∀ i, (poly (p i)).totalDegree ≤ d)
    (hdesc : ∀ z, ∃ c : K, coeff z (C a⁻¹ * ∑ i, poly (p i)) = algebraMap K E c)
    (hn : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, poly (p i)) ≠ 0) :
    let e := finrank K E
    let first := firstOriginalBlock (fun j => poly (p j)) hn
    let src := adjusted a p first
    let blocks := fun i => compiled A B (src i)
    let budget := mergeBudget b r e (localBudget r (fun i => poly (blocks i)))
    m = r * e ∧
    (∑ i, work A B (src i)) ≤ ∑ i, workBudget m e ((p i).size + 4) ∧
    ∃ dag : FiniteDAG (SlotVars n) K,
      let out := compiled bitBasis A dag
      certificate m d (∑ i, poly (p i)) (poly out) ∧
      dag.size ≤ budget ∧ work bitBasis A dag ≤ workBudget r r budget ∧
      out.size ≤ gates r budget ∧
      let tables := tableBits m r e + tableBits r 1 r
      m + tables + (∑ i, (payload m (p i) + payload m (src i) + payload r (blocks i))) +
        payload r dag + payload 1 out ≤
      m + tables + (∑ i, ((p i).size * m + ((p i).size + 4) * m +
        gates e ((p i).size + 4) * r)) + budget * r + gates r budget := by
  let e := finrank K E
  let first := firstOriginalBlock (fun j => poly (p j)) hn
  let src := adjusted a p first
  let blocks := fun i => compiled A B (src i)
  have hr : finrank (ZMod 2) K = r := by rw [finrank_eq_card_basis A, Fintype.card_fin]
  have hm : m = r * e := by
    have h := Module.finrank_mul_finrank (ZMod 2) K E
    rw [hr, finrank_eq_card_basis B, Fintype.card_fin] at h
    exact h.symm
  have hK : Fintype.card K = 2 ^ r := by simpa using Module.card_fintype A
  have hE : Fintype.card E = 2 ^ (r * e) := by rw [← hm]; simpa using Module.card_fintype B
  obtain ⟨u, hu⟩ := descentWitness a ha _ hdesc
  have hs (i : Fin b) := compiled_spec A B (src i) _ (adjusted_poly a ha p vars hd hv u hu first i)
  refine ⟨hm, Finset.sum_le_sum (fun i _ => (hs i).2.1), ?_⟩
  obtain ⟨repair, dag, hcert, hpoly, hsize⟩ :=
    assembled hK hE a ha p vars hd hv hdeg u hu hn (fun i => poly (blocks i))
      (fun i => (hs i).1)
  have hmap : poly dag = map (algebraMap (ZMod 2) K) repair := by
    rw [hpoly, mapSlot, show baseMap K = algebraMap (ZMod 2) K from Subsingleton.elim _ _]
  obtain ⟨hout, hw, hg⟩ := compiled_spec bitBasis A dag repair hmap
  rw [hr] at hw hg
  have hg' := hg.trans (gates_mono r hsize)
  refine ⟨dag, ?_, hsize, hw.trans (workBudget_mono r r hsize), hg', ?_⟩
  · rw [hout, hm]
    exact hcert
  · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ?_ _)
      ((payload_le r dag).trans (Nat.mul_le_mul_right _ hsize))) ?_
    · apply Finset.sum_le_sum
      intro i _
      exact Nat.add_le_add (Nat.add_le_add (payload_le m (p i)) (payload_le m (src i)))
        ((payload_le r (blocks i)).trans (Nat.mul_le_mul_right _ (hs i).2.2))
    · exact (payload_le 1 _).trans (by rw [Nat.mul_one]; exact hg')

end
end P06ProjectiveCoordinateRoot

open MvPolynomial Module P06TwoTreeCircuit P06SubfieldNorm P06ProjectiveOriginalInput P06ProjectiveCoordinateRoot

theorem solution {K E : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
    {b n r m d : ℕ} [Fintype E] [Fintype K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
    [IsScalarTower (ZMod 2) K E]
    (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin m) (ZMod 2) E)
    (a : E) (ha : a ≠ 0) (p : Fin b → FiniteDAG (Fin n) E)
    (vars : Fin b → Finset (Fin n)) (hd : Pairwise (fun i j => Disjoint (vars i) (vars j)))
    (hv : ∀ i z, coeff z (poly (p i)) ≠ 0 → z.support ⊆ vars i)
    (hdeg : ∀ i, (poly (p i)).totalDegree ≤ d)
    (hdesc : ∀ z, ∃ c : K, coeff z (C a⁻¹ * ∑ i, poly (p i)) = algebraMap K E c)
    (hn : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, poly (p i)) ≠ 0) :
    let e := finrank K E
    let first := firstOriginalBlock (fun j => poly (p j)) hn
    let src := adjusted a p first
    let blocks := fun i => compiled A B (src i)
    let budget := mergeBudget b r e (localBudget r (fun i => poly (blocks i)))
    m = r * e ∧
    (∑ i, work A B (src i)) ≤ ∑ i, workBudget m e ((p i).size + 4) ∧
    ∃ dag : FiniteDAG (SlotVars n) K,
      let out := compiled bitBasis A dag
      certificate m d (∑ i, poly (p i)) (poly out) ∧
      dag.size ≤ budget ∧ work bitBasis A dag ≤ workBudget r r budget ∧
      out.size ≤ gates r budget ∧
      let tables := tableBits m r e + tableBits r 1 r
      m + tables + (∑ i, (payload m (p i) + payload m (src i) + payload r (blocks i))) +
        payload r dag + payload 1 out ≤
      m + tables + (∑ i, ((p i).size * m + ((p i).size + 4) * m +
        gates e ((p i).size + 4) * r)) + budget * r + gates r budget := by
  exact P06ProjectiveCoordinateRoot.projective_coordinate_root A B a ha p vars hd hv hdeg hdesc hn

#print axioms P06ProjectiveCoordinateRoot.projective_coordinate_root
#print axioms solution
