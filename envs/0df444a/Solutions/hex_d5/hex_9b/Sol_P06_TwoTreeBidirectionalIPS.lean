-- Prove2me | solution 1 for P06_TwoTreeBidirectionalIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:19:50.414842+00:00
-- url     : https://prove2.me/submissions/18da1613-ff2d-4306-abd6-f304bdea79e1

import Definitions.hex_d0.hex_52.Def_P06_TwoTreeIPS

section
namespace P06TwoTreeCircuit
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
theorem substitute_eval {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    (bank : FiniteDAG τ C) (replacementOutput : σ → Fin bank.size)
    (source : FiniteDAG σ C) (coeff : C →+* R) (ρ : τ → R) :
    (substitute bank replacementOutput source).eval coeff ρ =
      source.eval coeff (fun s => evalAt bank coeff ρ (replacementOutput s)) := by
  exact OrderedProgram.run_substitute bank.nodes replacementOutput source.nodes coeff ρ
    source.output

theorem substitute_size {σ τ C : Type} (bank : FiniteDAG τ C)
    (replacementOutput : σ → Fin bank.size) (source : FiniteDAG σ C) :
    (substitute bank replacementOutput source).size = bank.size + source.size := rfl

theorem substitute_size_bound {σ τ C : Type} [Fintype σ]
    (bank : FiniteDAG τ C) (replacementOutput : σ → Fin bank.size)
    (source : FiniteDAG σ C) :
    (substitute bank replacementOutput source).size ≤
      bank.size + source.size + Fintype.card σ := by
  rw [substitute_size]
  omega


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

theorem packSumFamily_eval {τ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (family : Fin n ⊕ Fin m → FiniteDAG τ C)
    (coeff : C →+* R) (ρ : τ → R) :
    ∀ i,
      OrderedProgram.run (packSumFamily family).nodes coeff ρ
        ((packSumFamily family).output i) =
      FiniteDAG.eval (family i) coeff ρ := by
  intro i
  cases i with
  | inl j =>
      simp only [packSumFamily, Sum.elim_inl]
      rw [OrderedProgram.run_append_prefix]
      exact packFamily_eval n (fun i => family (.inl i)) coeff ρ j
  | inr j =>
      simp only [packSumFamily, Sum.elim_inr]
      calc
        _ = OrderedProgram.run
            (packFamily m (fun j => family (.inr j))).nodes coeff ρ
              ((packFamily m (fun j => family (.inr j))).output j) :=
          OrderedProgram.run_append
            (packFamily n (fun i => family (.inl i))).nodes
            (packFamily m (fun j => family (.inr j))).nodes coeff ρ
            ((packFamily m (fun j => family (.inr j))).output j)
        _ = FiniteDAG.eval (family (.inr j)) coeff ρ :=
          packFamily_eval m (fun j => family (.inr j)) coeff ρ j

theorem substituteSumFamily_size {τ C : Type} {n m : ℕ}
    (family : Fin n ⊕ Fin m → FiniteDAG τ C)
    (source : FiniteDAG (Fin n ⊕ Fin m) C) :
    (substituteSumFamily family source).size =
      source.size + sumFamilyNodeCount family := by
  simp [substituteSumFamily, packSumFamily, packFamily_size,
    sumFamilyNodeCount, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem substituteSumFamily_eval {τ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (family : Fin n ⊕ Fin m → FiniteDAG τ C)
    (source : FiniteDAG (Fin n ⊕ Fin m) C) (coeff : C →+* R) (ρ : τ → R) :
    (substituteSumFamily family source).eval coeff ρ =
      source.eval coeff (fun i => (family i).eval coeff ρ) := by
  let bank := packSumFamily family
  change OrderedProgram.run
      (OrderedProgram.substituteProgram bank.nodes bank.output source.nodes) coeff ρ
        (Fin.natAdd bank.size source.output) =
      OrderedProgram.run source.nodes coeff
        (fun i => FiniteDAG.eval (family i) coeff ρ) source.output
  have hsub := OrderedProgram.run_substitute bank.nodes bank.output source.nodes coeff ρ
    source.output
  rw [hsub]
  congr 1
  funext i
  exact packSumFamily_eval family coeff ρ i



theorem run_eval₂ {σ α : Type} {m : ℕ}
    (p : OrderedProgram σ (ZMod 2) m)
    (values : σ → MvPolynomial α (ZMod 2)) :
    ∀ i : Fin m,
      MvPolynomial.eval₂ (MvPolynomial.C) values
        (OrderedProgram.run p (MvPolynomial.C) MvPolynomial.X i) =
      OrderedProgram.run p (MvPolynomial.C) values i := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @snoc m p op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op with
        | input s => simp [OrderedProgram.run, MvPolynomial.eval₂_X]
        | wire j => simp [OrderedProgram.run, ih j]
        | constant c => simp [OrderedProgram.run, MvPolynomial.eval₂_C]
        | add a b => simp [OrderedProgram.run, ih a, ih b]
        | mul a b => simp [OrderedProgram.run, ih a, ih b]
      · intro j
        simp [OrderedProgram.run, Fin.lastCases_castSucc, ih]

theorem substituteSumFamily_aeval {α : Type} {n m : ℕ}
    (family : Fin n ⊕ Fin m → F₂Circuit α)
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    polynomialValue (substituteSumFamily family source) =
      MvPolynomial.aeval (fun i => polynomialValue (family i))
        (polynomialValue source) := by
  calc
    _ = source.eval MvPolynomial.C (fun i => polynomialValue (family i)) :=
      substituteSumFamily_eval family source MvPolynomial.C MvPolynomial.X
    _ = MvPolynomial.aeval (fun i => polynomialValue (family i))
        (polynomialValue source) := by
      symm
      exact run_eval₂ source.nodes (fun i => polynomialValue (family i)) source.output


end P06TwoTreeCircuit

end

section
namespace P06CNFPullback

noncomputable section
/-- Split a source monomial's total exponent into its `x` and `Y` parts. -/
theorem sourceExponent_split {n m : ℕ}
    (e : Sum (Fin n) (Fin m) →₀ ℕ) :
    e.sum (fun _ k => k) =
      (∑ i : Fin n, e (Sum.inl i)) + (∑ j : Fin m, e (Sum.inr j)) := by
  classical
  rw [Finsupp.sum_fintype, Fintype.sum_sum_type] <;> simp

/-- Degree of a substituted monomial with unit-degree `x` slots and
`H`-degree `Y` slots. -/
theorem aeval_monomial_degree_bound {n m : ℕ} {α : Type*}
    (x : Fin n → Poly α) (y : Fin m → Poly α) (H : ℕ)
    (hx : ∀ i, (x i).totalDegree ≤ 1)
    (hy : ∀ j, (y j).totalDegree ≤ H)
    (e : Sum (Fin n) (Fin m) →₀ ℕ) (c : K) :
    (MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.monomial e c)).totalDegree ≤
      (∑ i : Fin n, e (Sum.inl i)) +
        H * (∑ j : Fin m, e (Sum.inr j)) := by
  classical
  let wt : Sum (Fin n) (Fin m) → ℕ :=
    Sum.elim (fun _ => 1) (fun _ => H)
  have hweighted :
      (∑ z : Sum (Fin n) (Fin m), e z * wt z) =
        (∑ i : Fin n, e (Sum.inl i)) +
          H * (∑ j : Fin m, e (Sum.inr j)) := by
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mul_one]
    have hysum :
        (∑ j : Fin m, e (Sum.inr j) * H) =
          H * (∑ j : Fin m, e (Sum.inr j)) := by
      calc
        (∑ j : Fin m, e (Sum.inr j) * H) =
            (∑ j : Fin m, e (Sum.inr j)) * H := by
              rw [← Finset.sum_mul]
        _ = H * (∑ j : Fin m, e (Sum.inr j)) := by rw [mul_comm]
    rw [hysum]
  have hfactor (z : Sum (Fin n) (Fin m)) :
      ((Sum.elim x y z) ^ e z).totalDegree ≤ e z * wt z := by
    cases z with
    | inl i =>
        simpa [wt] using
          (MvPolynomial.totalDegree_pow (x i) (e (Sum.inl i))).trans
            (Nat.mul_le_mul_left (e (Sum.inl i)) (hx i))
    | inr j =>
        simpa [wt] using
          (MvPolynomial.totalDegree_pow (y j) (e (Sum.inr j))).trans
            (Nat.mul_le_mul_left (e (Sum.inr j)) (hy j))
  have hprod :
      (∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z).totalDegree ≤
        ∑ z : Sum (Fin n) (Fin m), e z * wt z := by
    calc
      _ ≤ ∑ z : Sum (Fin n) (Fin m),
          ((Sum.elim x y z) ^ e z).totalDegree :=
        MvPolynomial.totalDegree_finsetProd Finset.univ _
      _ ≤ _ := Finset.sum_le_sum fun z _ => hfactor z
  have hmon : (MvPolynomial.monomial e c : Poly (Sum (Fin n) (Fin m))) =
      MvPolynomial.C c * ∏ z : Sum (Fin n) (Fin m),
        (MvPolynomial.X z) ^ e z := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype] <;> simp
  have heval :
      MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.monomial e c) =
        MvPolynomial.C c *
          ∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z := by
    rw [hmon]
    simp
  calc
    _ = (MvPolynomial.C c *
        ∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z).totalDegree := by
          rw [heval]
    _ ≤ (∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z).totalDegree := by
          simpa using (MvPolynomial.totalDegree_mul
            (MvPolynomial.C c)
            (∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z))
    _ ≤ _ := hprod.trans_eq hweighted

/-- Refined total-degree bound for substituting arbitrary low-degree source slots.
The `x` slots grow by at most one, while the `Y` contribution is charged only
for its source-slot exponent sum. -/
theorem aeval_totalDegree_refined_bound {n m : ℕ} {α : Type*}
    (p : Poly (Sum (Fin n) (Fin m)))
    (x : Fin n → Poly α) (y : Fin m → Poly α) (H : ℕ)
    (hH : 1 ≤ H)
    (hx : ∀ i, (x i).totalDegree ≤ 1)
    (hy : ∀ j, (y j).totalDegree ≤ H) :
    (MvPolynomial.aeval (Sum.elim x y) p).totalDegree ≤
      p.totalDegree + sourceYDegree p * (H - 1) := by
  classical
  have hrepr : p =
      ∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p) :=
    p.as_sum
  have heval :
      MvPolynomial.aeval (Sum.elim x y) p =
        ∑ e ∈ p.support,
          MvPolynomial.aeval (Sum.elim x y)
            (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    calc
      MvPolynomial.aeval (Sum.elim x y) p =
          MvPolynomial.aeval (Sum.elim x y)
            (∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p)) :=
        congrArg (MvPolynomial.aeval (Sum.elim x y)) hrepr
      _ = _ := by rw [map_sum]
  calc
    (MvPolynomial.aeval (Sum.elim x y) p).totalDegree =
        (∑ e ∈ p.support,
          MvPolynomial.aeval (Sum.elim x y)
            (MvPolynomial.monomial e (MvPolynomial.coeff e p))).totalDegree := by rw [heval]
    _ ≤ p.totalDegree + sourceYDegree p * (H - 1) := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro e he
      have hsource := MvPolynomial.le_totalDegree (p := p) he
      have hySlot : (∑ j : Fin m, e (Sum.inr j)) ≤ sourceYDegree p := by
        unfold sourceYDegree
        exact Finset.le_sup (f := fun e => ∑ j : Fin m, e (Sum.inr j)) he
      have hweight :
          (∑ i : Fin n, e (Sum.inl i)) +
              H * (∑ j : Fin m, e (Sum.inr j)) =
            e.sum (fun _ k => k) +
              (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := by
        have hH' : H = (H - 1) + 1 := by omega
        calc
          (∑ i : Fin n, e (Sum.inl i)) +
              H * (∑ j : Fin m, e (Sum.inr j)) =
            (∑ i : Fin n, e (Sum.inl i)) +
              ((H - 1) + 1) * (∑ j : Fin m, e (Sum.inr j)) :=
                congrArg (fun h => (∑ i : Fin n, e (Sum.inl i)) +
                  h * (∑ j : Fin m, e (Sum.inr j))) hH'
          _ = (∑ i : Fin n, e (Sum.inl i)) +
                ((H - 1) * (∑ j : Fin m, e (Sum.inr j)) +
                  (∑ j : Fin m, e (Sum.inr j))) := by
                    rw [Nat.add_mul]
                    simp only [one_mul]
          _ = ((∑ i : Fin n, e (Sum.inl i)) +
                (∑ j : Fin m, e (Sum.inr j))) +
                (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := by ac_rfl
          _ = e.sum (fun _ k => k) +
                (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := by
                    rw [← sourceExponent_split]
      calc
        (MvPolynomial.aeval (Sum.elim x y)
            (MvPolynomial.monomial e (MvPolynomial.coeff e p))).totalDegree
            ≤ (∑ i : Fin n, e (Sum.inl i)) +
                H * (∑ j : Fin m, e (Sum.inr j)) :=
          aeval_monomial_degree_bound x y H hx hy e (MvPolynomial.coeff e p)
        _ = e.sum (fun _ k => k) +
              (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := hweight
        _ ≤ p.totalDegree + (H - 1) * sourceYDegree p := by
          exact Nat.add_le_add hsource (Nat.mul_le_mul_left _ hySlot)
        _ = p.totalDegree + sourceYDegree p * (H - 1) := by rw [Nat.mul_comm]



end
end P06CNFPullback

end

section
open MvPolynomial

namespace P06CertificateComposition

noncomputable section

def variableSource {n : ℕ} {α β : Type*} (repr : Fin n → α) :
    Fin n → Poly (α ⊕ β) := fun i => X (Sum.inl (repr i))

def translate {n m : ℕ} {α β : Type*} (repr : Fin n → α)
    (slots : Fin m → Poly (α ⊕ β))
    (certificate : Poly (Fin n ⊕ Fin m)) : Poly (α ⊕ β) :=
  MvPolynomial.aeval (Sum.elim (variableSource repr) slots) certificate

/-- The two IPS identities are preserved when each old slot has a zero-preserving lift. -/
theorem translate_certificate {n m : ℕ} {α β : Type*} (repr : Fin n → α)
    (oldGen : Fin m → Poly (Fin n)) (newGen : β → Poly α)
    (slots : Fin m → Poly (α ⊕ β))
    (certificate : Poly (Fin n ⊕ Fin m))
    (hzero : MvPolynomial.aeval zeroValues certificate = 0)
    (hone : MvPolynomial.aeval (generatorValues oldGen) certificate = 1)
    (hslotzero : ∀ j, MvPolynomial.aeval zeroValues (slots j) = 0)
    (hslotgen : ∀ j, MvPolynomial.aeval (generatorValues newGen) (slots j) =
      MvPolynomial.rename repr (oldGen j)) :
    MvPolynomial.aeval zeroValues (translate repr slots certificate) = 0 ∧
    MvPolynomial.aeval (generatorValues newGen) (translate repr slots certificate) = 1 := by
  have hzeroHom :
      (MvPolynomial.aeval (zeroValues : α ⊕ β → Poly α)).comp
          (MvPolynomial.aeval (Sum.elim (variableSource repr) slots)) =
        (MvPolynomial.rename repr).comp (MvPolynomial.aeval zeroValues) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i => simp [zeroValues, variableSource]
    | inr j => simpa [zeroValues] using hslotzero j
  have honeHom :
      (MvPolynomial.aeval (generatorValues newGen)).comp
          (MvPolynomial.aeval (Sum.elim (variableSource repr) slots)) =
        (MvPolynomial.rename repr).comp (MvPolynomial.aeval (generatorValues oldGen)) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i => simp [generatorValues, variableSource]
    | inr j => simpa [generatorValues] using hslotgen j
  constructor
  · have h := AlgHom.congr_fun hzeroHom certificate
    simpa only [AlgHom.comp_apply, translate, hzero, map_zero] using h
  · have h := AlgHom.congr_fun honeHom certificate
    simpa only [AlgHom.comp_apply, translate, hone, map_one] using h

/-- The substitution bound counts original polynomial variables and source slots separately. -/
theorem translate_degree {n m : ℕ} {α β : Type*} (repr : Fin n → α)
    (slots : Fin m → Poly (α ⊕ β))
    (certificate : Poly (Fin n ⊕ Fin m)) (H : ℕ)
    (hH : 1 ≤ H) (hslots : ∀ j, (slots j).totalDegree ≤ H) :
    (translate repr slots certificate).totalDegree ≤
      certificate.totalDegree + P06CNFPullback.sourceYDegree certificate * (H - 1) := by
  classical
  apply P06CNFPullback.aeval_totalDegree_refined_bound certificate
    (variableSource repr) slots H hH
  · intro i
    simp [variableSource]
  · exact hslots

/-- Substitution does not introduce a directed-edge slot that no lift uses. -/
theorem translate_uses_allowed_edges {n m : ℕ} {α γ : Type*}
    (repr : Fin n → α) (E : α → α → Prop)
    (slots : Fin m → Poly (α ⊕ ((α × α) ⊕ γ)))
    (certificate : Poly (Fin n ⊕ Fin m))
    (hslots : ∀ j e, Sum.inr (Sum.inl e) ∈ (slots j).vars → E e.1 e.2) :
    ∀ e, Sum.inr (Sum.inl e) ∈ (translate repr slots certificate).vars → E e.1 e.2 := by
  classical
  intro e he
  have he' : Sum.inr (Sum.inl e) ∈
      (MvPolynomial.bind₁ (Sum.elim (variableSource repr) slots) certificate).vars := by
    simpa [translate, MvPolynomial.aeval_eq_bind₁] using he
  obtain ⟨v, _, hv⟩ :=
    MvPolynomial.mem_vars_bind₁ (Sum.elim (variableSource repr) slots) certificate he'
  cases v with
  | inl i => simp [variableSource] at hv
  | inr j => exact hslots j e hv

/-- Full arbitrary-certificate composition, with exact degree accounting. -/
theorem translate_certificate_with_degree {n m : ℕ} {α β : Type*} (repr : Fin n → α)
    (oldGen : Fin m → Poly (Fin n)) (newGen : β → Poly α)
    (slots : Fin m → Poly (α ⊕ β))
    (certificate : Poly (Fin n ⊕ Fin m)) (H : ℕ)
    (hzero : MvPolynomial.aeval zeroValues certificate = 0)
    (hone : MvPolynomial.aeval (generatorValues oldGen) certificate = 1)
    (hslotzero : ∀ j, MvPolynomial.aeval zeroValues (slots j) = 0)
    (hslotgen : ∀ j, MvPolynomial.aeval (generatorValues newGen) (slots j) =
      MvPolynomial.rename repr (oldGen j))
    (hH : 1 ≤ H) (hslots : ∀ j, (slots j).totalDegree ≤ H) :
    MvPolynomial.aeval zeroValues (translate repr slots certificate) = 0 ∧
    MvPolynomial.aeval (generatorValues newGen) (translate repr slots certificate) = 1 ∧
    (translate repr slots certificate).totalDegree ≤
      certificate.totalDegree + P06CNFPullback.sourceYDegree certificate * (H - 1) := by
  exact ⟨(translate_certificate repr oldGen newGen slots certificate hzero hone hslotzero hslotgen).1,
    (translate_certificate repr oldGen newGen slots certificate hzero hone hslotzero hslotgen).2,
    translate_degree repr slots certificate H hH hslots⟩


end
end P06CertificateComposition

end

section
open MvPolynomial

namespace P06TwoTree

variable {N : Type*} {u v : N}

noncomputable section

def certificate : {a b : N} → Path N a b → Source N
  | _, _, .edge a b => X (Sum.inr (a, b))
  | _, _, .join (u := a) (w := c) l r =>
      certificate l * (1 + X (Sum.inl c)) + X (Sum.inl a) * certificate r

def Expr.eval : Expr N → Source N
  | .one => 1
  | .var v => X v
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

def Expr.size : Expr N → ℕ
  | .one | .var _ => 1
  | .add a b | .mul a b => 1 + a.size + b.size

def pathEdges : {a b : N} → Path N a b → ℕ
  | _, _, .edge _ _ => 1
  | _, _, .join l r => pathEdges l + pathEdges r

theorem pathExpr_eval (p : Path N u v) : (pathExpr p).eval = certificate p := by
  induction p <;> simp_all [pathExpr, Expr.eval, certificate]

theorem pathExpr_size (p : Path N u v) : (pathExpr p).size + 7 = 8 * pathEdges p := by
  induction p <;> simp_all [pathExpr, Expr.size, pathEdges] <;> omega

def zeroValues : N ⊕ (N × N) → Target N :=
  Sum.elim X (fun _ => 0)

def edgeValues : N ⊕ (N × N) → Target N :=
  Sum.elim X (fun e => X e.1 * (1 + X e.2))

private theorem add_self_poly (p : Target N) : p + p = 0 := by
  have htwo : (2 : Target N) = 0 := by
    change (MvPolynomial.C (2 : K) : Target N) = 0
    have htwoK : (2 : K) = 0 := by decide
    rw [htwoK]
    simp
  calc
    p + p = (2 : Target N) * p := by ring
    _ = 0 := by rw [htwo]; simp

private theorem compose_identity (a b c : Target N) :
    (a * (1 + b)) * (1 + c) + a * (b * (1 + c)) = a * (1 + c) := by
  calc
    _ = a * (1 + c) * ((1 + b) + b) := by ring
    _ = a * (1 + c) := by rw [add_assoc, add_self_poly, add_zero, mul_one]

/-- Both ordinary polynomial identities hold for every indexed path tree. -/
theorem certificate_zero (p : Path N u v) :
    MvPolynomial.aeval zeroValues (certificate p) = 0 := by
  induction p with
  | edge a b => simp [certificate, zeroValues]
  | @join a b c l r ihl ihr =>
      simp only [certificate, map_add, map_mul, ihl, ihr, zero_mul, mul_zero, add_zero]

theorem certificate_edge_substitution (p : Path N u v) :
    MvPolynomial.aeval edgeValues (certificate p) = X u * (1 + X v) := by
  induction p with
  | edge a b => simp [certificate, edgeValues]
  | @join a b c l r ihl ihr =>
      simp only [certificate, map_add, map_mul, map_one, ihl, ihr]
      simp only [MvPolynomial.aeval_X, edgeValues, Sum.elim_inl]
      exact compose_identity (X a) (X b) (X c)

theorem certificate_degree (p : Path N u v) :
    (certificate p).totalDegree ≤ height p + 1 := by
  induction p with
  | edge a b => simp [certificate, height]
  | @join a b c l r ihl ihr =>
      simp only [certificate, height]
      have hplus := MvPolynomial.totalDegree_add
        (1 : Source N) (X (Sum.inl c))
      have hleft := MvPolynomial.totalDegree_mul
        (certificate l) (1 + X (Sum.inl c))
      have hright := MvPolynomial.totalDegree_mul
        (X (Sum.inl a)) (certificate r)
      have hsum := MvPolynomial.totalDegree_add
        (certificate l * (1 + X (Sum.inl c))) (X (Sum.inl a) * certificate r)
      simp only [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X] at hplus hright
      omega

/-- Add lifts of both implications to recover the endpoint equality. -/
def equalityLift {x y : N} (forward : Path N x y) (backward : Path N y x) : Source N :=
  certificate forward + certificate backward

theorem equalityLift_zero {x y : N} (forward : Path N x y) (backward : Path N y x) :
    MvPolynomial.aeval zeroValues (equalityLift forward backward) = 0 := by
  simp only [equalityLift, map_add, certificate_zero, add_zero]

theorem equalityLift_edge_substitution {x y : N}
    (forward : Path N x y) (backward : Path N y x) :
    MvPolynomial.aeval edgeValues (equalityLift forward backward) = X x + X y := by
  simp only [equalityLift, map_add, certificate_edge_substitution]
  calc
    _ = X x + X y + (X x * X y + X x * X y) := by ring
    _ = X x + X y := by rw [add_self_poly, add_zero]

theorem equalityLift_degree {x y : N} (forward : Path N x y) (backward : Path N y x) :
    (equalityLift forward backward).totalDegree ≤
      max (height forward) (height backward) + 1 := by
  have hf := certificate_degree forward
  have hb := certificate_degree backward
  have hs := MvPolynomial.totalDegree_add (certificate forward) (certificate backward)
  dsimp [equalityLift]
  omega

/-- Path certificates contain no edge slot outside the path's allowed edges. -/
theorem certificate_uses_only_edges (E : N → N → Prop) (p : Path N u v)
    (hp : UsesEdges E p) :
    ∀ e : N × N, Sum.inr e ∈ (certificate p).vars → E e.1 e.2 := by
  classical
  induction p with
  | edge a b =>
      intro e he
      have heq : e = (a, b) := by simpa [certificate] using he
      subst e
      exact hp
  | @join a b c l r ihl ihr =>
      rcases hp with ⟨hl, hr⟩
      intro e he
      have hadd := (MvPolynomial.vars_add_subset
        (certificate l * (1 + X (Sum.inl c)))
        (X (Sum.inl a) * certificate r)) he
      simp only [Finset.mem_union] at hadd
      rcases hadd with hleft | hright
      · have hm := (MvPolynomial.vars_mul (certificate l) (1 + X (Sum.inl c))) hleft
        simp only [Finset.mem_union] at hm
        rcases hm with he | he
        · exact ihl hl e he
        · have hc := (MvPolynomial.vars_add_subset (1 : Source N) (X (Sum.inl c))) he
          simp at hc
      · have hm := (MvPolynomial.vars_mul (X (Sum.inl a)) (certificate r)) hright
        simp only [Finset.mem_union] at hm
        rcases hm with he | he
        · simp at he
        · exact ihr hr e he

theorem equalityLift_uses_only_edges (E : N → N → Prop) {x y : N}
    (forward : Path N x y) (backward : Path N y x)
    (hf : UsesEdges E forward) (hb : UsesEdges E backward) :
    ∀ e : N × N, Sum.inr e ∈ (equalityLift forward backward).vars → E e.1 e.2 := by
  classical
  intro e he
  have hadd := (MvPolynomial.vars_add_subset
    (certificate forward) (certificate backward)) he
  simp only [Finset.mem_union] at hadd
  rcases hadd with hf' | hb'
  · exact certificate_uses_only_edges E forward hf e hf'
  · exact certificate_uses_only_edges E backward hb e hb'

end
end P06TwoTree

end

section
namespace P06TwinGraph
theorem edge_in_source_slots {k : ℕ} {a b : Node} (h : Edge k a b) :
    (a, b) ∈ incidentSlots k a := by
  cases h with
  | downInternal p b h => cases b <;> simp [incidentSlots, downChild, h]
  | downLeaf p b h => cases b <;> simp [incidentSlots, downChild, h]
  | upInternal p b h => simp [incidentSlots, upParent]
  | upLeaf p b h => simp [incidentSlots]
  | roots h => simp [incidentSlots, upParent]

theorem edge_in_target_slots {k : ℕ} {a b : Node} (h : Edge k a b) :
    (a, b) ∈ incidentSlots k b := by
  cases h with
  | downInternal p b h => simp [incidentSlots, downParent]
  | downLeaf p b h => simp [incidentSlots]
  | upInternal p b h => cases b <;> simp [incidentSlots, upChild, h]
  | upLeaf p b h => cases b <;> simp [incidentSlots, upChild, h]
  | roots h => simp [incidentSlots, downParent]

/-- Any node is incident to at most three distinct encoded implication slots. -/
theorem incident_bound (k : ℕ) (v : Node) :
    (incidentSlots k v).length ≤ 3 ∧
    ∀ a b, Edge k a b → (a = v ∨ b = v) → (a, b) ∈ incidentSlots k v := by
  constructor
  · cases v <;> simp [incidentSlots]
  · intro a b h hv
    rcases hv with rfl | rfl
    · exact edge_in_source_slots h
    · exact edge_in_target_slots h

/-- Leaves have only two implication slots, leaving one original-clause occurrence. -/
theorem leaf_incident_bound (k : ℕ) (p : List Bool) :
    (incidentSlots k (.leaf p)).length = 2 ∧
    ∀ a b, Edge k a b → (a = .leaf p ∨ b = .leaf p) →
      (a, b) ∈ incidentSlots k (.leaf p) := by
  exact ⟨rfl, (incident_bound k (.leaf p)).2⟩

theorem words_complete (p : List Bool) : p ∈ words p.length := by
  induction p with
  | nil => simp [words]
  | cons b p ih =>
      cases b <;> simp [words, ih]

theorem prefixes_complete (k : ℕ) (p : List Bool) (hp : p.length < k) :
    p ∈ prefixes k := by
  induction k generalizing p with
  | zero => simp at hp
  | succ k ih =>
      cases p with
      | nil => simp [prefixes]
      | cons b p =>
          have hp' : p.length < k := by simp at hp; omega
          have hm := ih p hp'
          cases b <;> simp [prefixes, hm]

theorem edge_endpoints_valid {k : ℕ} {a b : Node} (h : Edge k a b) :
    Valid k a ∧ Valid k b := by
  cases h <;> simp [Valid, List.length_append] at * <;> omega

theorem valid_node_in_list (k : ℕ) (v : Node) (hv : Valid k v) : v ∈ nodes k := by
  cases v with
  | down p => simp [nodes, Valid] at hv ⊢; exact prefixes_complete k p hv
  | up p => simp [nodes, Valid] at hv ⊢; exact prefixes_complete k p hv
  | leaf p =>
      have hw : p ∈ words k := by
        have hv' : p.length = k := hv
        rw [← hv']
        exact words_complete p
      simp [nodes, hw]

theorem edge_in_possibleEdges {k : ℕ} {a b : Node} (h : Edge k a b) :
    (a, b) ∈ possibleEdges k := by
  apply List.mem_flatMap.mpr
  exact ⟨a, valid_node_in_list k a (edge_endpoints_valid h).1, edge_in_source_slots h⟩

theorem possibleEdges_size (k : ℕ) : (possibleEdges k).length ≤ 3 * (nodes k).length := by
  have haux (l : List Node) : (l.flatMap (incidentSlots k)).length ≤ 3 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
        have ha := (incident_bound k a).1
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
  exact haux (nodes k)

end P06TwinGraph

end

section
open MvPolynomial P06TwoTree

namespace P06TwoTreeClause

variable {N : Type*}
noncomputable section

def embed (p : Source N) : ClauseSource N := MvPolynomial.rename Sum.inl p

def sourceLiteral (v : N) (neg : Bool) : ClauseSource N :=
  if neg then 1 + X (Sum.inl (Sum.inl v)) else X (Sum.inl (Sum.inl v))

def cloneProduct (clone : Fin 3 → N) (sign : Fin 3 → Bool) : Target N :=
  targetLiteral (clone 0) (sign 0) * targetLiteral (clone 1) (sign 1) *
    targetLiteral (clone 2) (sign 2)

def zeroValues3 : ((N ⊕ (N × N)) ⊕ Unit) → Target N :=
  Sum.elim zeroValues (fun _ => 0)

def edgeValues3 (clone : Fin 3 → N) (sign : Fin 3 → Bool) :
    ((N ⊕ (N × N)) ⊕ Unit) → Target N :=
  Sum.elim edgeValues (fun _ => cloneProduct clone sign)

/-- Only listed directed-edge slots may occur in a translated clause. -/
def AllowedEdges (E : N → N → Prop) (p : ClauseSource N) : Prop :=
  ∀ e : N × N, Sum.inl (Sum.inr e) ∈ p.vars → E e.1 e.2

end
end P06TwoTreeClause

end

section
open MvPolynomial

namespace P06TwoTreeCombined

open P06TwinGraph P06TwoTree P06TwoTreeClause
theorem mapPath_height {A B : Type*} (f : A → B) {a b : A} (p : Path A a b) :
    height (mapPath f p) = height p := by
  induction p <;> simp_all [mapPath, height]

theorem mapPath_uses {A B : Type*} (f : A → B) (E : A → A → Prop)
    (F : B → B → Prop) (hmap : ∀ a b, E a b → F (f a) (f b))
    {a b : A} (p : Path A a b) (hp : UsesEdges E p) :
    UsesEdges F (mapPath f p) := by
  induction p with
  | edge a b => exact hmap a b hp
  | join l r ihl ihr => exact ⟨ihl hp.1, ihr hp.2⟩

end P06TwoTreeCombined

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph P06TwoTreeCombined

namespace P06GlobalSlots

noncomputable section

variable {N : Type*} {c : ℕ}

def pathVariable : N ⊕ (N × N) → N ⊕ ((N × N) ⊕ Fin c) :=
  Sum.elim Sum.inl (fun e => Sum.inr (Sum.inl e))

/-- A clause-indexed mapping needs no default clause when the formula is empty. -/
def clauseVariableAt (j : Fin c) : (N ⊕ (N × N)) ⊕ Unit → N ⊕ ((N × N) ⊕ Fin c) :=
  Sum.elim pathVariable (fun _ => Sum.inr (Sum.inr j))

def embedPath (p : Source N) : GlobalSource N c := MvPolynomial.rename pathVariable p

def embedClause (j : Fin c) (p : ClauseSource N) : GlobalSource N c :=
  MvPolynomial.rename (clauseVariableAt j) p

def globalZero : N ⊕ ((N × N) ⊕ Fin c) → Target N := Sum.elim X (fun _ => 0)

theorem embedPath_zero (p : Source N) :
    MvPolynomial.aeval globalZero (embedPath (c := c) p) = MvPolynomial.aeval zeroValues p := by
  rw [embedPath, MvPolynomial.aeval_rename]
  have hf : (globalZero (N := N) (c := c)) ∘ (pathVariable (N := N) (c := c)) =
      (zeroValues : N ⊕ (N × N) → Target N) := by
    funext v
    cases v <;> rfl
  rw [hf]

theorem embedPath_values (clauses : Fin c → Target N) (p : Source N) :
    MvPolynomial.aeval (globalValues clauses) (embedPath p) = MvPolynomial.aeval edgeValues p := by
  rw [embedPath, MvPolynomial.aeval_rename]
  have hf : globalValues clauses ∘ pathVariable = (edgeValues : N ⊕ (N × N) → Target N) := by
    funext v
    cases v <;> rfl
  rw [hf]

theorem embedClause_zero (j : Fin c) (p : ClauseSource N) :
    MvPolynomial.aeval globalZero (embedClause j p) = MvPolynomial.aeval zeroValues3 p := by
  rw [embedClause, MvPolynomial.aeval_rename]
  have hf : globalZero ∘ clauseVariableAt j =
      (zeroValues3 : (N ⊕ (N × N)) ⊕ Unit → Target N) := by
    funext v
    cases v with
    | inl w => cases w <;> rfl
    | inr u => cases u; rfl
  rw [hf]

theorem embedClause_values (clauses : Fin c → Target N) (j : Fin c)
    (clone : Fin 3 → N) (sign : Fin 3 → Bool) (p : ClauseSource N)
    (hj : clauses j = cloneProduct clone sign) :
    MvPolynomial.aeval (globalValues clauses) (embedClause j p) =
      MvPolynomial.aeval (edgeValues3 clone sign) p := by
  rw [embedClause, MvPolynomial.aeval_rename]
  have hf : globalValues clauses ∘ clauseVariableAt j = edgeValues3 clone sign := by
    funext v
    cases v with
    | inl w => cases w <;> rfl
    | inr u => cases u; exact hj
  rw [hf]

theorem embedPath_degree (p : Source N) :
    (embedPath (c := c) p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le pathVariable p

theorem embedClause_degree (j : Fin c) (p : ClauseSource N) :
    (embedClause j p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le (clauseVariableAt j) p

theorem embedPath_allowed (E : N → N → Prop) (p : Source N)
    (hp : ∀ e : N × N, Sum.inr e ∈ p.vars → E e.1 e.2) :
    Allowed E (embedPath (c := c) p) := by
  classical
  intro e he
  obtain ⟨v, hv, heq⟩ := MvPolynomial.mem_vars_rename pathVariable p he
  cases v with
  | inl x => simp [pathVariable] at heq
  | inr edge =>
      have h : edge = e := by simpa [pathVariable] using heq
      subst edge
      exact hp e hv

theorem embedClause_allowed (E : N → N → Prop) (j : Fin c) (p : ClauseSource N)
    (hp : AllowedEdges E p) : Allowed E (embedClause j p) := by
  classical
  intro e he
  obtain ⟨v, hv, heq⟩ := MvPolynomial.mem_vars_rename (clauseVariableAt j) p he
  cases v with
  | inl w =>
      cases w with
      | inl x => simp [clauseVariableAt, pathVariable] at heq
      | inr edge =>
          have h : edge = e := by simpa [clauseVariableAt, pathVariable] using heq
          subst edge
          exact hp e hv
  | inr u => simp [clauseVariableAt] at heq

end
end P06GlobalSlots

end

section
open P06TwoTree P06TwinGraph P06OccurrenceBound

namespace P06ActiveAllocation

noncomputable section

private def activePositionFiberEquiv {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) :
    (Σ g : Fin n, ActivePosition vars active g) ≃ ActiveLiteralPosition active where
  toFun s := ⟨s.2.1, s.2.2.1⟩
  invFun p := ⟨vars p.1.1 p.1.2, ⟨p.1, p.2, rfl⟩⟩
  left_inv := by
    rintro ⟨g, ⟨q, hactive, hvar⟩⟩
    cases hvar
    rfl
  right_inv := by intro p; apply Subtype.ext; rfl

theorem active_positions_partition {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) :
    (∑ g : Fin n, Fintype.card (ActivePosition vars active g)) =
      activeLiteralCount active := by
  have h := Fintype.card_congr (activePositionFiberEquiv vars active)
  rw [Fintype.card_sigma] at h
  exact h

theorem active_slots_sum_le {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) :
    (∑ g : Fin n, activeSlotsFor vars active g) ≤ n + activeLiteralCount active := by
  calc
    (∑ g : Fin n, activeSlotsFor vars active g) ≤
        ∑ g : Fin n, (1 + Fintype.card (ActivePosition vars active g)) := by
      apply Finset.sum_le_sum
      intro g _
      dsimp [activeSlotsFor]
      omega
    _ = n + activeLiteralCount active := by
      simp [Finset.sum_add_distrib, active_positions_partition]

theorem active_clause_occurrences_le_one {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (clone : Fin c → Fin 3 → List Bool)
    (active : Fin c → Fin 3 → Bool)
    (hinj : Function.Injective (fun p : ActiveLiteralPosition active =>
      activeOccurrenceVertex vars clone p.1)) (v : Var n) :
    (activeClauseOccurrences vars clone active v).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have heq := hp'.2.trans hq'.2.symm
  have hsub : (⟨p, hp'.1⟩ : ActiveLiteralPosition active) =
      ⟨q, hq'.1⟩ := hinj heq
  exact congrArg Subtype.val hsub

theorem no_active_occurrence_down {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (clone : Fin c → Fin 3 → List Bool)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) (p : List Bool) :
    activeClauseOccurrences vars clone active (g, .down p) = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have h := (Finset.mem_filter.mp hq).2.2
  have heq := (Prod.mk.inj h).2
  cases heq

theorem no_active_occurrence_up {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (clone : Fin c → Fin 3 → List Bool)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) (p : List Bool) :
    activeClauseOccurrences vars clone active (g, .up p) = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have h := (Finset.mem_filter.mp hq).2.2
  have heq := (Prod.mk.inj h).2
  cases heq

/-- Selected-tree node totals depend on the number of real active positions. -/
theorem total_active_tree_size_bound {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool)
    (depth : Fin n → ℕ)
    (hsize : ∀ g, (nodes (depth g)).length + 2 ≤ 6 * activeSlotsFor vars active g) :
    (∑ g : Fin n, ((nodes (depth g)).length + 2)) ≤
      6 * (n + activeLiteralCount active) := by
  calc
    (∑ g : Fin n, ((nodes (depth g)).length + 2)) ≤
        ∑ g : Fin n, 6 * activeSlotsFor vars active g :=
      Finset.sum_le_sum (fun g _ => hsize g)
    _ = 6 * (∑ g : Fin n, activeSlotsFor vars active g) := by rw [Finset.mul_sum]
    _ ≤ 6 * (n + activeLiteralCount active) :=
      Nat.mul_le_mul_left 6 (active_slots_sum_le vars active)

/-- Every selected tree contributes at most three times its assigned leaf slots
to the directed-edge cover. -/
theorem total_active_edge_cover_bound {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool)
    (depth : Fin n → ℕ)
    (hsize : ∀ g, (nodes (depth g)).length + 2 ≤ 6 * activeSlotsFor vars active g) :
    (∑ g : Fin n, (possibleEdges (depth g)).length) ≤
      18 * (n + activeLiteralCount active) := by
  calc
    (∑ g : Fin n, (possibleEdges (depth g)).length) ≤
        ∑ g : Fin n, 18 * activeSlotsFor vars active g := by
      apply Finset.sum_le_sum
      intro g _
      have h := possibleEdges_size (depth g)
      have hs := hsize g
      omega
    _ = 18 * (∑ g : Fin n, activeSlotsFor vars active g) := by rw [Finset.mul_sum]
    _ ≤ 18 * (n + activeLiteralCount active) :=
      Nat.mul_le_mul_left 18 (active_slots_sum_le vars active)

theorem three_active_occurrences_per_vertex {n c : ℕ}
    (depth : Fin n → ℕ) (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool)
    (active : Fin c → Fin 3 → Bool)
    (hinj : Function.Injective (fun p : ActiveLiteralPosition active =>
      activeOccurrenceVertex vars clone p.1)) (v : Var n) :
    (incidentSlots (depth v.1) v.2).length +
      (activeClauseOccurrences vars clone active v).card ≤ 3 := by
  rcases v with ⟨g, v⟩
  cases v with
  | leaf p =>
      have h := active_clause_occurrences_le_one vars clone active hinj (g, .leaf p)
      simp [incidentSlots]
      omega
  | down p =>
      rw [no_active_occurrence_down vars clone active g p]
      simp [incidentSlots]
  | up p =>
      rw [no_active_occurrence_up vars clone active g p]
      simp [incidentSlots]


end
end P06ActiveAllocation

end

section
open P06TwinGraph P06TwoTree P06TwoTreeCombined

namespace P06DeterministicPath

set_option maxHeartbeats 300000

theorem castPathEnd_height {A : Type*} {a b c : A} (p : Path A a b) (h : b = c) :
    height (castPathEnd p h) = height p := by
  cases h
  rfl

theorem castPathEnd_uses {A : Type*} (E : A → A → Prop) {a b c : A}
    (p : Path A a b) (h : b = c) :
    UsesEdges E (castPathEnd p h) ↔ UsesEdges E p := by
  cases h
  rfl

theorem castPathStart_height {A : Type*} {a b c : A} (p : Path A b c) (h : a = b) :
    height (castPathStart p h) = height p := by
  cases h
  rfl

theorem castPathStart_uses {A : Type*} (E : A → A → Prop) {a b c : A}
    (p : Path A b c) (h : a = b) :
    UsesEdges E (castPathStart p h) ↔ UsesEdges E p := by
  cases h
  rfl

theorem balancedPathBuild_spec (E : Node → Node → Prop) (f : ℕ → Node)
    (h start n : ℕ) (hn : 0 < n) (hbound : n ≤ 2 ^ h)
    (hedges : ∀ i, start ≤ i → i < start + n → E (f i) (f (i + 1))) :
    height (balancedPathBuild E f h start n hn hbound hedges) ≤ h ∧
      UsesEdges E (balancedPathBuild E f h start n hn hbound hedges) := by
  induction h generalizing start n with
  | zero =>
      have hn1 : n = 1 := by simp at hbound; omega
      subst n
      constructor
      · simp [balancedPathBuild, height]
      · change E (f start) (f (start + 1))
        exact hedges start (by omega) (by omega)
  | succ h ih =>
      by_cases hsmall : n ≤ 2 ^ h
      · have hs := ih start n hn hsmall hedges
        have hpath : balancedPathBuild E f (h + 1) start n hn hbound hedges =
            balancedPathBuild E f h start n hn hsmall hedges := by
          simp [balancedPathBuild, hsmall]
        rw [hpath]
        exact ⟨Nat.le_succ_of_le hs.1, hs.2⟩
      · let m := 2 ^ h
        have hm : 0 < m := by dsimp [m]; exact pow_pos (by decide : 0 < (2 : ℕ)) h
        have hpow : 2 ^ (h + 1) = m + m := by simp [m, pow_succ, Nat.mul_two]
        have hlt : m < n := by simpa [m] using Nat.lt_of_not_ge hsmall
        have hrest : 0 < n - m ∧ n - m ≤ 2 ^ h := by
          rw [hpow] at hbound
          constructor <;> dsimp [m] at * <;> omega
        let l := balancedPathBuild E f h start m hm (by simp [m])
          (fun i hi hj => hedges i hi (by omega))
        let r := balancedPathBuild E f h (start + m) (n - m) hrest.1 hrest.2
          (fun i hi hj => hedges i (by omega) (by omega))
        have hl := ih start m hm (by simp [m])
          (fun i hi hj => hedges i hi (by omega))
        have hr := ih (start + m) (n - m) hrest.1 hrest.2
          (fun i hi hj => hedges i (by omega) (by omega))
        have hl' : height l ≤ h ∧ UsesEdges E l := by simpa [l] using hl
        have hr' : height r ≤ h ∧ UsesEdges E r := by simpa [r] using hr
        have hend : start + m + (n - m) = start + n := by omega
        have hEnd : f (start + m + (n - m)) = f (start + n) := congrArg f hend
        have hpath : balancedPathBuild E f (h + 1) start n hn hbound hedges =
            castPathEnd (Path.join l r) hEnd := by
          simp [balancedPathBuild, hsmall, l, r, m]
        rw [hpath]
        change height (castPathEnd (Path.join l r) hEnd) ≤ h + 1 ∧
          UsesEdges E (castPathEnd (Path.join l r) hEnd)
        constructor
        · rw [castPathEnd_height]
          change max (height l) (height r) + 1 ≤ h + 1
          omega
        · rw [castPathEnd_uses]
          exact ⟨hl'.2, hr'.2⟩

theorem deterministic_leaf_path {k : ℕ} (p q : List Bool)
    (hp : p.length = k) (hq : q.length = k) (hk : 0 < k) :
    ∃ path : Path Node (.leaf p) (.leaf q),
      UsesEdges (Edge k) path ∧ height path ≤ Nat.clog 2 (2 * k + 1) := by
  let f := leafRouteNodeFromList k p q
  have hroute (i : ℕ) (hi : i < 2 * k + 1) :
      Edge k (f i) (f (i + 1)) := by
    simpa [f, leafRouteNodeFromList_eq] using leafRouteNode_edge hp hq hk i hi
  let path := balancedPathBuild (Edge k) f (Nat.clog 2 (2 * k + 1))
    0 (2 * k + 1) (by omega) (Nat.le_pow_clog (by decide) (2 * k + 1))
    (fun i _ hi => hroute i (by omega))
  have hspec := balancedPathBuild_spec (Edge k) f
    (Nat.clog 2 (2 * k + 1)) 0 (2 * k + 1) (by omega)
    (Nat.le_pow_clog (by decide) (2 * k + 1))
    (fun i _ hi => hroute i (by omega))
  have hstart : f 0 = .leaf p := by
    simp [f, leafRouteNodeFromList_eq, leafRouteNode]
  have hend : f (0 + (2 * k + 1)) = .leaf q := by
    have hneq : 2 * k + 1 ≠ 0 := by omega
    have hnotup : ¬ (2 * k + 1 ≤ k) := by omega
    have hnotdown : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    simp [f, leafRouteNodeFromList_eq, leafRouteNode, hneq, hnotup, hnotdown]
  let p₁ := castPathStart path hstart.symm
  let p₂ := castPathEnd p₁ hend
  have hheight : height p₂ ≤ Nat.clog 2 (2 * k + 1) := by
    calc
      height p₂ = height p₁ := castPathEnd_height p₁ hend
      _ = height path := castPathStart_height path hstart.symm
      _ ≤ Nat.clog 2 (2 * k + 1) := hspec.1
  have huses : UsesEdges (Edge k) p₂ := by
    have h₁ : UsesEdges (Edge k) p₁ ↔ UsesEdges (Edge k) path :=
      castPathStart_uses (Edge k) path hstart.symm
    have h₂ : UsesEdges (Edge k) p₂ ↔ UsesEdges (Edge k) p₁ :=
      castPathEnd_uses (Edge k) p₁ hend
    exact h₂.mpr (h₁.mpr hspec.2)
  exact ⟨p₂, huses, hheight⟩


end P06DeterministicPath

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwoTreeCombined P06TwinGraph

namespace P06TwoTreeMask

noncomputable section

variable {N : Type*}

def maskedSourceFactor (active : Bool) (v : N) (sign : Bool) : ClauseSource N :=
  if active then sourceLiteral v sign else 1

def maskedClauseLift (old clone : Fin 3 → N) (active : Fin 3 → Bool)
    (sign : Fin 3 → Bool) (H : Fin 3 → Source N) : ClauseSource N :=
  X (Sum.inr ()) +
    embed (H 0) * maskedSourceFactor (active 1) (clone 1) (sign 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2) +
    maskedSourceFactor (active 0) (old 0) (sign 0) * embed (H 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2) +
    maskedSourceFactor (active 0) (old 0) (sign 0) *
      maskedSourceFactor (active 1) (old 1) (sign 1) * embed (H 2)

private theorem add_self_target (p : Target N) : p + p = 0 := by
  have hchar : (2 : K) = 0 := by decide
  calc
    p + p = (2 : Target N) * p := by ring
    _ = 0 := by
      rw [show (2 : Target N) = 0 by
        change MvPolynomial.C (2 : K) = 0
        rw [hchar]
        simp]
      simp

private theorem literal_difference (old clone : N) (sign : Bool) :
    targetLiteral old sign + targetLiteral clone sign = X old + X clone := by
  cases sign
  · rfl
  · simp only [targetLiteral, ↓reduceIte]
    calc
      _ = X old + X clone + (1 + 1) := by ring
      _ = X old + X clone := by rw [add_self_target (1 : Target N)]; simp

private theorem maskedFactor_sum (active : Bool) (old clone : N) (sign : Bool) :
    maskedTargetFactor active old sign + maskedTargetFactor active clone sign =
      (if active then X old + X clone else 0) := by
  cases active
  · simp [maskedTargetFactor, add_self_target]
  · exact literal_difference old clone sign

private theorem maskedFactor_eval (q : Target N) (active : Bool) (v : N) (sign : Bool) :
    MvPolynomial.aeval (Sum.elim edgeValues (fun _ => q))
      (maskedSourceFactor active v sign) =
      maskedTargetFactor active v sign := by
  cases active <;> cases sign <;>
    simp [maskedSourceFactor, maskedTargetFactor, sourceLiteral,
      targetLiteral, edgeValues]

private theorem embed_eval (q : Target N) (p : Source N) :
    MvPolynomial.aeval
      (Sum.elim edgeValues (fun _ => q)) (embed p) =
        MvPolynomial.aeval edgeValues p := by
  rw [embed, MvPolynomial.aeval_rename]
  rfl
private theorem embed_zero_eval (p : Source N) :
    MvPolynomial.aeval (Sum.elim zeroValues (fun _ => 0)) (embed p) =
      MvPolynomial.aeval zeroValues p := by
  rw [embed, MvPolynomial.aeval_rename]
  rfl

private theorem maskedFactor_zero_eval (active : Bool) (v : N) (sign : Bool) :
    MvPolynomial.aeval (Sum.elim zeroValues (fun _ => 0))
      (maskedSourceFactor active v sign) =
      maskedTargetFactor active v sign := by
  cases active <;> cases sign <;>
    simp [maskedSourceFactor, maskedTargetFactor, sourceLiteral,
      targetLiteral, zeroValues]

/-- The zero slot vanishes for all three-width masks, including the empty mask. -/
theorem maskedClauseLift_zero (old clone : Fin 3 → N)
    (active : Fin 3 → Bool) (sign : Fin 3 → Bool) (H : Fin 3 → Source N)
    (hzero : ∀ i, MvPolynomial.aeval zeroValues (H i) = 0) :
    MvPolynomial.aeval (Sum.elim zeroValues (fun _ => 0))
      (maskedClauseLift old clone active sign H) = 0 := by
  simp only [maskedClauseLift, map_add, map_mul, embed_zero_eval,
    maskedFactor_zero_eval, MvPolynomial.aeval_X, Sum.elim_inr, hzero,
    zero_mul, mul_zero, add_zero]
private theorem maskedSourceFactor_degree (active : Bool) (v : N) (sign : Bool) :
    (maskedSourceFactor active v sign).totalDegree ≤ 1 := by
  cases active
  · simp [maskedSourceFactor]
  · cases sign
    · simp [maskedSourceFactor, sourceLiteral]
    · have h := MvPolynomial.totalDegree_add
        (1 : ClauseSource N) (X (Sum.inl (Sum.inl v)))
      simpa [maskedSourceFactor, sourceLiteral] using h

/-- The masked telescope increases witness degree by at most two. -/
theorem maskedClauseLift_degree (old clone : Fin 3 → N)
    (active : Fin 3 → Bool) (sign : Fin 3 → Bool) (H : Fin 3 → Source N)
    (d : ℕ) (hd : ∀ i, (H i).totalDegree ≤ d) :
    (maskedClauseLift old clone active sign H).totalDegree ≤ d + 2 := by
  have he (i : Fin 3) : (embed (H i)).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le Sum.inl (H i)).trans (hd i)
  have hf (i : Fin 3) (v : N) :
      (maskedSourceFactor (active i) v (sign i)).totalDegree ≤ 1 :=
    maskedSourceFactor_degree (active i) v (sign i)
  have h01 := MvPolynomial.totalDegree_mul
    (embed (H 0)) (maskedSourceFactor (active 1) (clone 1) (sign 1))
  have h012 := MvPolynomial.totalDegree_mul
    (embed (H 0) * maskedSourceFactor (active 1) (clone 1) (sign 1))
    (maskedSourceFactor (active 2) (clone 2) (sign 2))
  have h11 := MvPolynomial.totalDegree_mul
    (maskedSourceFactor (active 0) (old 0) (sign 0)) (embed (H 1))
  have h112 := MvPolynomial.totalDegree_mul
    (maskedSourceFactor (active 0) (old 0) (sign 0) * embed (H 1))
    (maskedSourceFactor (active 2) (clone 2) (sign 2))
  have h21 := MvPolynomial.totalDegree_mul
    (maskedSourceFactor (active 0) (old 0) (sign 0))
    (maskedSourceFactor (active 1) (old 1) (sign 1))
  have h212 := MvPolynomial.totalDegree_mul
    (maskedSourceFactor (active 0) (old 0) (sign 0) *
      maskedSourceFactor (active 1) (old 1) (sign 1)) (embed (H 2))
  have hs1 := MvPolynomial.totalDegree_add (X (Sum.inr ()) : ClauseSource N)
    (embed (H 0) * maskedSourceFactor (active 1) (clone 1) (sign 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2))
  have hs2 := MvPolynomial.totalDegree_add
    (X (Sum.inr ()) + embed (H 0) *
      maskedSourceFactor (active 1) (clone 1) (sign 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2))
    (maskedSourceFactor (active 0) (old 0) (sign 0) * embed (H 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2))
  have hs3 := MvPolynomial.totalDegree_add
    (X (Sum.inr ()) + embed (H 0) *
      maskedSourceFactor (active 1) (clone 1) (sign 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2) +
      maskedSourceFactor (active 0) (old 0) (sign 0) * embed (H 1) *
      maskedSourceFactor (active 2) (clone 2) (sign 2))
    (maskedSourceFactor (active 0) (old 0) (sign 0) *
      maskedSourceFactor (active 1) (old 1) (sign 1) * embed (H 2))
  simp only [MvPolynomial.totalDegree_X] at hs1 hs2 hs3
  dsimp [maskedClauseLift]
  have := he 0; have := he 1; have := he 2
  have := hf 1 (clone 1); have := hf 2 (clone 2)
  have := hf 0 (old 0); have := hf 1 (old 1)
  omega

def AllowedEdges (E : N → N → Prop) (p : ClauseSource N) : Prop :=
  ∀ e : N × N, Sum.inl (Sum.inr e) ∈ p.vars → E e.1 e.2
private theorem allowed_add (E : N → N → Prop) (p q : ClauseSource N)
    (hp : AllowedEdges E p) (hq : AllowedEdges E q) :
    AllowedEdges E (p + q) := by
  classical
  intro e he
  have h := (MvPolynomial.vars_add_subset p q) he
  simp only [Finset.mem_union] at h
  exact h.elim (hp e) (hq e)

private theorem allowed_mul (E : N → N → Prop) (p q : ClauseSource N)
    (hp : AllowedEdges E p) (hq : AllowedEdges E q) :
    AllowedEdges E (p * q) := by
  classical
  intro e he
  have h := (MvPolynomial.vars_mul p q) he
  simp only [Finset.mem_union] at h
  exact h.elim (hp e) (hq e)

private theorem maskedFactor_allowed (E : N → N → Prop) (active : Bool)
    (v : N) (sign : Bool) : AllowedEdges E (maskedSourceFactor active v sign) := by
  classical
  intro e he
  cases active <;> cases sign
  · simp [maskedSourceFactor] at he
  · simp [maskedSourceFactor] at he
  · simp [maskedSourceFactor, sourceLiteral] at he
  · have hv := (MvPolynomial.vars_add_subset
      (1 : ClauseSource N) (X (Sum.inl (Sum.inl v)))) he
    simp [sourceLiteral] at hv

private theorem embed_allowed (E : N → N → Prop) (p : Source N)
    (hp : ∀ e : N × N, Sum.inr e ∈ p.vars → E e.1 e.2) :
    AllowedEdges E (embed p) := by
  classical
  intro e he
  obtain ⟨s, hs, hEq⟩ := MvPolynomial.mem_vars_rename Sum.inl p he
  have hsEq : s = Sum.inr e := Sum.inl.inj hEq
  subst s
  exact hp e hs

private theorem clauseSlot_allowed (E : N → N → Prop) :
    AllowedEdges E (X (Sum.inr ()) : ClauseSource N) := by
  classical
  intro e he
  simp at he

/-- The only edge variables in the masked clause lift come from its witnesses. -/
theorem maskedClauseLift_allowed (E : N → N → Prop)
    (old clone : Fin 3 → N) (active : Fin 3 → Bool)
    (sign : Fin 3 → Bool) (H : Fin 3 → Source N)
    (hallowed : ∀ i e, Sum.inr e ∈ (H i).vars → E e.1 e.2) :
    AllowedEdges E (maskedClauseLift old clone active sign H) := by
  unfold maskedClauseLift
  apply allowed_add
  · apply allowed_add
    · apply allowed_add
      · exact clauseSlot_allowed E
      · apply allowed_mul
        · apply allowed_mul
          · exact embed_allowed E (H 0) (hallowed 0)
          · exact maskedFactor_allowed E (active 1) _ _
        · exact maskedFactor_allowed E (active 2) _ _
    · apply allowed_mul
      · apply allowed_mul
        · exact maskedFactor_allowed E (active 0) _ _
        · exact embed_allowed E (H 1) (hallowed 1)
      · exact maskedFactor_allowed E (active 2) _ _
  · apply allowed_mul
    · apply allowed_mul
      · exact maskedFactor_allowed E (active 0) _ _
      · exact maskedFactor_allowed E (active 1) _ _
    · exact embed_allowed E (H 2) (hallowed 2)

private theorem maskedClause_algebra (a b c x y z : Target N) :
    x * y * z + (a + x) * y * z + a * (b + y) * z +
      a * b * (c + z) = a * b * c := by
  calc
    _ = a * b * c + (x * y * z + x * y * z) +
        (a * y * z + a * y * z) + (a * b * z + a * b * z) := by ring
    _ = a * b * c := by simp [add_self_target]

/-- The active mask is a genuine factor mask: inactive positions disappear as 1.
The zero-slot marker substitutes to the masked original clause polynomial. -/
theorem maskedClauseLift_edge_substitution (old clone : Fin 3 → N)
    (active : Fin 3 → Bool) (sign : Fin 3 → Bool) (H : Fin 3 → Source N)
    (heq : ∀ i, MvPolynomial.aeval edgeValues (H i) =
      if active i then X (old i) + X (clone i) else 0) :
    MvPolynomial.aeval
      (Sum.elim edgeValues (fun _ => maskProduct active clone sign))
      (maskedClauseLift old clone active sign H) =
      maskProduct active old sign := by
  simp only [maskedClauseLift, map_add, map_mul, embed_eval,
    maskedFactor_eval, MvPolynomial.aeval_X, Sum.elim_inr,
    maskProduct, maskedTargetFactor]
  let a := maskedTargetFactor (active 0) (old 0) (sign 0)
  let b := maskedTargetFactor (active 1) (old 1) (sign 1)
  let c := maskedTargetFactor (active 2) (old 2) (sign 2)
  let x := maskedTargetFactor (active 0) (clone 0) (sign 0)
  let y := maskedTargetFactor (active 1) (clone 1) (sign 1)
  let z := maskedTargetFactor (active 2) (clone 2) (sign 2)
  have h0 : MvPolynomial.aeval edgeValues (H 0) = a + x := by
    rw [heq 0]
    have hs := maskedFactor_sum (active 0) (old 0) (clone 0) (sign 0)
    simpa [a, x] using hs.symm
  have h1 : MvPolynomial.aeval edgeValues (H 1) = b + y := by
    rw [heq 1]
    have hs := maskedFactor_sum (active 1) (old 1) (clone 1) (sign 1)
    simpa [b, y] using hs.symm
  have h2 : MvPolynomial.aeval edgeValues (H 2) = c + z := by
    rw [heq 2]
    have hs := maskedFactor_sum (active 2) (old 2) (clone 2) (sign 2)
    simpa [c, z] using hs.symm
  rw [h0, h1, h2]
  exact maskedClause_algebra _ _ _ _ _ _

end
end P06TwoTreeMask

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph
open P06TwoTreeCombined P06GlobalSlots P06CertificateComposition P06TwoTreeMask

set_option maxHeartbeats 1000000

namespace P06FiniteSupport

noncomputable section

/-- Path-tree endpoints inherit any predicate preserved by every edge. -/
theorem path_endpoints {A : Type*} (E : A → A → Prop) (P : A → Prop)
    (edge_ok : ∀ a b, E a b → P a ∧ P b) {a b : A} (p : Path A a b)
    (hp : UsesEdges E p) : P a ∧ P b := by
  induction p with
  | edge a b => exact edge_ok a b hp
  | @join a b c l r ihl ihr =>
      rcases hp with ⟨hl, hr⟩
      exact ⟨(ihl hl).1, (ihr hr).2⟩

/-- Every original-variable slot in a path certificate is a path endpoint or
an internal junction, hence is an endpoint of an allowed path edge. -/
theorem path_certificate_nodes {A : Type*} (E : A → A → Prop) (P : A → Prop)
    (edge_ok : ∀ a b, E a b → P a ∧ P b) {a b : A} (p : Path A a b)
    (hp : UsesEdges E p) :
    ∀ v, Sum.inl v ∈ (certificate p).vars → P v := by
  classical
  induction p with
  | edge a b =>
      intro v hv
      simp [certificate] at hv
  | @join a b c l r ihl ihr =>
      rcases hp with ⟨hl, hr⟩
      intro v hv
      have hadd := (MvPolynomial.vars_add_subset
        (certificate l * (1 + X (Sum.inl c)))
        (X (Sum.inl a) * certificate r)) hv
      simp only [Finset.mem_union] at hadd
      rcases hadd with hleft | hright
      · have hmul := (MvPolynomial.vars_mul
          (certificate l) (1 + X (Sum.inl c))) hleft
        simp only [Finset.mem_union] at hmul
        rcases hmul with hsub | hfactor
        · exact ihl hl v hsub
        · have hc : v = c := by
            have h := (MvPolynomial.vars_add_subset
              (1 : Source A) (X (Sum.inl c))) hfactor
            simp at h
            exact h
          subst v
          exact (path_endpoints E P edge_ok r hr).2
      · have hmul := (MvPolynomial.vars_mul
          (X (Sum.inl a)) (certificate r)) hright
        simp only [Finset.mem_union] at hmul
        rcases hmul with hfactor | hsub
        · have ha : v = a := by simpa using hfactor
          subst v
          exact (path_endpoints E P edge_ok l hl).1
        · exact ihr hr v hsub

theorem path_certificate_global_nodes {n : ℕ} (depth : Fin n → ℕ)
    {a b : Fin n × Node} (p : Path (Fin n × Node) a b)
    (hp : UsesEdges (groupedEdge depth) p) :
    ∀ v, Sum.inl v ∈ (certificate p).vars →
      v.2 ∈ nodes (depth v.1) := by
  have hedge_ok : ∀ x y, groupedEdge depth x y →
      (fun v : Fin n × Node => v.2 ∈ nodes (depth v.1)) x ∧
      (fun v : Fin n × Node => v.2 ∈ nodes (depth v.1)) y := by
    intro x y h
    rcases h with ⟨hgroup, hedge⟩
    have hv := edge_endpoints_valid hedge
    refine ⟨valid_node_in_list (depth x.1) x.2 hv.1, ?_⟩
    change y.2 ∈ nodes (depth y.1)
    rw [← hgroup]
    exact valid_node_in_list (depth x.1) y.2 hv.2
  exact path_certificate_nodes (groupedEdge depth)
    (fun v : Fin n × Node => v.2 ∈ nodes (depth v.1)) hedge_ok p hp

/-- Support of variables in an embedded clause source, ignoring edge slots. -/
def ClauseFiniteNodes {n : ℕ} (depth : Fin n → ℕ)
    (p : ClauseSource (Fin n × Node)) : Prop :=
  ∀ v : Fin n × Node, Sum.inl (Sum.inl v) ∈ p.vars →
    v.2 ∈ nodes (depth v.1)

def SourceFiniteNodes {n : ℕ} (depth : Fin n → ℕ)
    (p : Source (Fin n × Node)) : Prop :=
  ∀ v : Fin n × Node, Sum.inl v ∈ p.vars → v.2 ∈ nodes (depth v.1)

theorem equalityLift_finite_nodes {n : ℕ} (depth : Fin n → ℕ)
    {a b : Fin n × Node} (forward : Path (Fin n × Node) a b)
    (backward : Path (Fin n × Node) b a)
    (hforward : UsesEdges (groupedEdge depth) forward)
    (hbackward : UsesEdges (groupedEdge depth) backward) :
    SourceFiniteNodes depth (equalityLift forward backward) := by
  classical
  intro v hv
  have h := MvPolynomial.vars_add_subset
    (certificate forward) (certificate backward) hv
  simp only [Finset.mem_union] at h
  exact h.elim
    (path_certificate_global_nodes depth forward hforward v)
    (path_certificate_global_nodes depth backward hbackward v)

theorem embed_clause_finite_nodes {n : ℕ} (depth : Fin n → ℕ)
    (p : Source (Fin n × Node)) (hp : SourceFiniteNodes depth p) :
    ClauseFiniteNodes depth (embed p) := by
  classical
  intro v hv
  obtain ⟨s, hs, hEq⟩ := MvPolynomial.mem_vars_rename Sum.inl p hv
  have hsEq : s = Sum.inl v := by
    apply Sum.inl.inj
    exact hEq
  subst s
  exact hp v hs

theorem embed_path_finite_nodes {n c : ℕ} (depth : Fin n → ℕ)
    (p : Source (Fin n × Node)) (hp : SourceFiniteNodes depth p) :
    GlobalFiniteNodes depth (embedPath (c := c) p) := by
  classical
  intro v hv
  obtain ⟨s, hs, hEq⟩ := MvPolynomial.mem_vars_rename pathVariable p hv
  cases s with
  | inl x =>
      have heq : x = v := Sum.inl.inj hEq
      subst x
      exact hp v hs
  | inr e => simp [pathVariable] at hEq

theorem embed_global_clause_finite_nodes {n c : ℕ} (depth : Fin n → ℕ)
    (j : Fin c) (p : ClauseSource (Fin n × Node))
    (hp : ClauseFiniteNodes depth p) :
    GlobalFiniteNodes depth (embedClause j p) := by
  classical
  intro v hv
  obtain ⟨s, hs, hEq⟩ := MvPolynomial.mem_vars_rename (clauseVariableAt j) p hv
  cases s with
  | inl x =>
      cases x with
      | inl node =>
          have heq : node = v := by simpa [clauseVariableAt, pathVariable] using hEq
          subst node
          exact hp v hs
      | inr edge => simp [clauseVariableAt, pathVariable] at hEq
  | inr unit => simp [clauseVariableAt] at hEq

/-- Source-variable support survives substitution by certified slots and leaf representatives. -/
theorem translate_finite_nodes {n m c : ℕ} (depth : Fin n → ℕ)
    (repr : Fin n → Fin n × Node)
    (slots : Fin m → GlobalSource (Fin n × Node) c)
    (certificate : MvPolynomial (Fin n ⊕ Fin m) P06TwoTree.K)
    (hrepr : ∀ i, (repr i).2 ∈ nodes (depth (repr i).1))
    (hslots : ∀ j, GlobalFiniteNodes depth (slots j)) :
    GlobalFiniteNodes depth (translate repr slots certificate) := by
  classical
  intro v hv
  have hv' : Sum.inl v ∈
      (MvPolynomial.bind₁ (Sum.elim (variableSource repr) slots) certificate).vars := by
    simpa [translate, MvPolynomial.aeval_eq_bind₁] using hv
  obtain ⟨s, _, heq⟩ :=
    MvPolynomial.mem_vars_bind₁ (Sum.elim (variableSource repr) slots) certificate hv'
  cases s with
  | inl i =>
      have hreprEq : v = repr i := by
        simpa [variableSource, MvPolynomial.vars_X] using heq
      subst v
      exact hrepr i
  | inr j => exact hslots j v heq

private theorem clauseFinite_add {n : ℕ} {depth : Fin n → ℕ}
    {p q : ClauseSource (Fin n × Node)}
    (hp : ClauseFiniteNodes depth p) (hq : ClauseFiniteNodes depth q) :
    ClauseFiniteNodes depth (p + q) := by
  classical
  intro v hv
  have h := MvPolynomial.vars_add_subset p q hv
  simp only [Finset.mem_union] at h
  exact h.elim (hp v) (hq v)

private theorem clauseFinite_mul {n : ℕ} {depth : Fin n → ℕ}
    {p q : ClauseSource (Fin n × Node)}
    (hp : ClauseFiniteNodes depth p) (hq : ClauseFiniteNodes depth q) :
    ClauseFiniteNodes depth (p * q) := by
  classical
  intro v hv
  have h := MvPolynomial.vars_mul p q hv
  simp only [Finset.mem_union] at h
  exact h.elim (hp v) (hq v)

private theorem maskedFactor_finite_nodes {n : ℕ} (depth : Fin n → ℕ)
    (active sign : Bool) (v : Fin n × Node) (hv : v.2 ∈ nodes (depth v.1)) :
    ClauseFiniteNodes depth (maskedSourceFactor active v sign) := by
  classical
  intro w hw
  cases active with
  | false => simp [maskedSourceFactor] at hw
  | true =>
    cases sign with
    | false =>
      simp [maskedSourceFactor, sourceLiteral] at hw
      subst w
      exact hv
    | true =>
      have h := (MvPolynomial.vars_add_subset
        (1 : ClauseSource (Fin n × Node))
        (X (Sum.inl (Sum.inl v)))) hw
      simp [maskedSourceFactor, sourceLiteral] at h
      subst w
      exact hv

/-- The masked telescope introduces only its H-source variables and its
explicit old/clone leaf literals. -/
theorem maskedClauseLift_finite_nodes {n : ℕ} (depth : Fin n → ℕ)
    (old clone : Fin 3 → Fin n × Node) (active sign : Fin 3 → Bool)
    (H : Fin 3 → Source (Fin n × Node))
    (hH : ∀ i, SourceFiniteNodes depth (H i))
    (hold : ∀ i, (old i).2 ∈ nodes (depth (old i).1))
    (hclone : ∀ i, (clone i).2 ∈ nodes (depth (clone i).1)) :
    ClauseFiniteNodes depth (maskedClauseLift old clone active sign H) := by
  classical
  unfold maskedClauseLift
  apply clauseFinite_add
  · apply clauseFinite_add
    · apply clauseFinite_add
      · intro v hv
        simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hv
        cases hv
      · apply clauseFinite_mul
        · apply clauseFinite_mul
          · exact embed_clause_finite_nodes depth (H 0) (hH 0)
          · exact maskedFactor_finite_nodes depth (active 1) (sign 1) (clone 1) (hclone 1)
        · exact maskedFactor_finite_nodes depth (active 2) (sign 2) (clone 2) (hclone 2)
    · apply clauseFinite_mul
      · apply clauseFinite_mul
        · exact maskedFactor_finite_nodes depth (active 0) (sign 0) (old 0) (hold 0)
        · exact embed_clause_finite_nodes depth (H 1) (hH 1)
      · exact maskedFactor_finite_nodes depth (active 2) (sign 2) (clone 2) (hclone 2)
  · apply clauseFinite_mul
    · apply clauseFinite_mul
      · exact maskedFactor_finite_nodes depth (active 0) (sign 0) (old 0) (hold 0)
      · exact maskedFactor_finite_nodes depth (active 1) (sign 1) (old 1) (hold 1)
    · exact embed_clause_finite_nodes depth (H 2) (hH 2)

end
end P06FiniteSupport

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph
open P06TwoTreeCombined P06GlobalSlots P06TwoTreeReverse P06TwoTreeMask

namespace P06MaskedReverse

noncomputable section

def cloneGenerator {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool) (active sign : Fin c → Fin 3 → Bool) :
    Fin c → Target (NewVar n) :=
  fun j => maskProduct (active j)
    (fun i => (vars j i, Node.leaf (clone j i))) (sign j)

theorem masked_clone_projects {n : ℕ} (vars : Fin 3 → Fin n)
    (clone : Fin 3 → List Bool) (active sign : Fin 3 → Bool) :
    MvPolynomial.rename Prod.fst
      (maskProduct active (fun i => (vars i, Node.leaf (clone i))) sign) =
      maskProduct active vars sign := by
  have h (i : Fin 3) :
      MvPolynomial.rename Prod.fst
        (maskedTargetFactor (active i) (vars i, Node.leaf (clone i)) (sign i)) =
      maskedTargetFactor (active i) (vars i) (sign i) := by
    cases ha : active i <;> cases hs : sign i <;>
      simp [maskedTargetFactor, targetLiteral, ha, hs]
  simp only [maskProduct, map_mul, h]

private theorem reverse_zero_map {n c : ℕ} :
    (MvPolynomial.aeval (oldZero (n := n) (c := c))).comp
        (MvPolynomial.rename (reverseVariable (n := n) (c := c))) =
      (MvPolynomial.rename Prod.fst).comp
        (MvPolynomial.aeval (globalZero (N := NewVar n) (c := c))) := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | inl x => simp [oldZero, reverseVariable, globalZero]
  | inr q => cases q <;> simp [oldZero, reverseVariable, globalZero]

/-- Projection of a valid double-tree certificate preserves the source identities
and cannot increase total source degree, including clauses of width 0, 1 or 2. -/
theorem masked_reverse_certificate {n c : ℕ} (depth : Fin n → ℕ)
    (vars : Fin c → Fin 3 → Fin n) (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool) (S : GlobalSource (NewVar n) c)
    (hlegal : Allowed (groupedEdge depth) S)
    (hzero : MvPolynomial.aeval globalZero S = 0)
    (hone : MvPolynomial.aeval
      (globalValues (cloneGenerator vars clone active sign)) S = 1) :
    MvPolynomial.aeval oldZero (reverseCertificate S) = 0 ∧
    MvPolynomial.aeval (oldValues vars active sign) (reverseCertificate S) = 1 ∧
    (reverseCertificate S).totalDegree ≤ S.totalDegree := by
  have hz := AlgHom.congr_fun (reverse_zero_map (n := n) (c := c)) S
  have hzero' : MvPolynomial.aeval oldZero (reverseCertificate S) = 0 := by
    simpa only [AlgHom.comp_apply, reverseCertificate, hzero, map_zero] using hz
  have hv :
      ∀ (v : NewVar n ⊕ ((NewVar n × NewVar n) ⊕ Fin c)), v ∈ S.vars →
        (MvPolynomial.aeval (oldValues vars active sign)).comp
            (MvPolynomial.rename reverseVariable) (X v : GlobalSource (NewVar n) c) =
          (MvPolynomial.rename Prod.fst).comp
            (MvPolynomial.aeval (globalValues (cloneGenerator vars clone active sign)))
              (X v : GlobalSource (NewVar n) c) := by
    intro v hmem
    cases v with
    | inl x => simp [oldValues, reverseVariable, globalValues]
    | inr q =>
        cases q with
        | inl e =>
            have he := hlegal e hmem
            rcases he with ⟨hgroup, _⟩
            simp [oldValues, reverseVariable, globalValues, hgroup]
        | inr j =>
            simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X]
            change maskProduct (active j) (vars j) (sign j) =
              MvPolynomial.rename Prod.fst
                (cloneGenerator vars clone active sign j)
            exact (masked_clone_projects (vars j) (clone j) (active j) (sign j)).symm
  let f : GlobalSource (NewVar n) c →+* Target (Fin n) :=
    ((MvPolynomial.aeval (oldValues vars active sign)).comp
      (MvPolynomial.rename reverseVariable)).toRingHom
  let g : GlobalSource (NewVar n) c →+* Target (Fin n) :=
    ((MvPolynomial.rename Prod.fst).comp
      (MvPolynomial.aeval (globalValues (cloneGenerator vars clone active sign)))).toRingHom
  have hcoeff : f.comp MvPolynomial.C = g.comp MvPolynomial.C := by
    ext a
    simp [f, g]
  have heval : f S = g S := by
    apply MvPolynomial.hom_congr_vars hcoeff
    · intro v hv1 hv2
      exact hv v hv1
    · rfl
  have hone' : MvPolynomial.aeval (oldValues vars active sign) (reverseCertificate S) = 1 := by
    change MvPolynomial.aeval (oldValues vars active sign) (reverseCertificate S) =
      MvPolynomial.rename Prod.fst
        (MvPolynomial.aeval (globalValues (cloneGenerator vars clone active sign)) S)
      at heval
    rw [hone, map_one] at heval
    exact heval
  exact ⟨hzero', hone', MvPolynomial.totalDegree_rename_le reverseVariable S⟩


end
end P06MaskedReverse

end

section
open MvPolynomial P06TwoTree P06TwoTreeMask P06MaskedFullCertificate

namespace P06TwoTreeCircuit

private theorem rename_maskedTargetFactor_check {n : ℕ} (rep : Fin n → List Bool)
    (active : Bool) (v : Fin n) (sign : Bool) :
    MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
        (P06TwoTreeMask.maskedTargetFactor active v sign) =
      P06TwoTreeMask.maskedTargetFactor active
        (P06MaskedFullCertificate.representative rep v) sign := by
  cases active <;> cases sign <;>
    simp [P06TwoTreeMask.maskedTargetFactor, P06TwoTreeClause.targetLiteral,
      P06MaskedFullCertificate.representative]

theorem clause_slot_generator_identity_check {n c m : ℕ}
    (kind : Fin m → Fin n ⊕ Fin c) (vars : Fin c → Fin 3 → Fin n)
    (rep : Fin n → List Bool) (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool) (j : Fin m) (k : Fin c)
    (hkind : kind j = Sum.inr k) (H : Fin 3 → P06TwoTree.Source (Fin n × P06TwinGraph.Node))
    (hHeq : ∀ q, MvPolynomial.aeval P06TwoTree.edgeValues (H q) =
      if active k q then
        X (vars k q, P06TwinGraph.Node.leaf (rep (vars k q))) +
          X (vars k q, P06TwinGraph.Node.leaf (clone k q)) else 0) :
    MvPolynomial.aeval
      (Sum.elim P06TwoTree.edgeValues
        (fun _ => P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign k))
      (P06TwoTreeMask.maskedClauseLift
        (fun q => (vars k q, P06TwinGraph.Node.leaf (rep (vars k q))))
        (fun q => (vars k q, P06TwinGraph.Node.leaf (clone k q)))
        (active k) (sign k) H) =
      MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
        (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j) := by
  let oldNode : Fin 3 → Fin n × P06TwinGraph.Node :=
    fun q => (vars k q, P06TwinGraph.Node.leaf (rep (vars k q)))
  let cloneNode : Fin 3 → Fin n × P06TwinGraph.Node :=
    fun q => (vars k q, P06TwinGraph.Node.leaf (clone k q))
  have hgen := P06TwoTreeMask.maskedClauseLift_edge_substitution
    oldNode cloneNode (active k) (sign k) H hHeq
  have hrename :
      MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
          (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j) =
        P06TwoTreeMask.maskProduct (active k)
          (fun q => P06MaskedFullCertificate.representative rep (vars k q))
          (sign k) := by
    simp only [P06MaskedFullCertificate.maskedOldGenerator, hkind,
      P06TwoTreeMask.maskProduct, map_mul, rename_maskedTargetFactor_check]
  rw [hrename]
  simpa [P06MaskedFullCertificate.maskedCloneGenerator, oldNode, cloneNode,
    P06MaskedFullCertificate.representative] using hgen


end P06TwoTreeCircuit

end

section
open MvPolynomial

namespace P06TwoTreeCircuit
private theorem rename_maskedTargetFactor {n : ℕ} (rep : Fin n → List Bool)
    (active : Bool) (v : Fin n) (sign : Bool) :
    MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
        (P06TwoTreeMask.maskedTargetFactor active v sign) =
      P06TwoTreeMask.maskedTargetFactor active
        (P06MaskedFullCertificate.representative rep v) sign := by
  cases active <;> cases sign <;>
    simp [P06TwoTreeMask.maskedTargetFactor, P06TwoTreeClause.targetLiteral,
      P06MaskedFullCertificate.representative]


open P06TwoTree P06TwinGraph

noncomputable section

variable {N : Type}
variable {α : Type}

theorem inputCircuit_polynomial {α : Type} (x : α) :
    polynomialValue (inputCircuit x) = X x := by
  change OrderedProgram.run (OrderedProgram.snoc OrderedProgram.nil (.input x))
    MvPolynomial.C X (Fin.last 0) = X x
  rfl


theorem oneCircuit_polynomial {α : Type} :
    polynomialValue (oneCircuit (α := α)) = 1 := by
  change OrderedProgram.run (OrderedProgram.snoc OrderedProgram.nil (.constant 1))
    MvPolynomial.C X (Fin.last 0) = 1
  rfl

theorem addCircuit_polynomial {α : Type} (a b : F₂Circuit α) :
    polynomialValue (addCircuit a b) = polynomialValue a + polynomialValue b := by
  simp only [polynomialValue, addCircuit, FiniteDAG.eval, FiniteDAG.evalAt,
    OrderedProgram.run, Fin.lastCases_last]
  rw [OrderedProgram.run_append_prefix a.nodes b.nodes MvPolynomial.C MvPolynomial.X a.output,
    OrderedProgram.run_append a.nodes b.nodes MvPolynomial.C MvPolynomial.X b.output]

theorem zeroCircuit_polynomial {α : Type} :
    polynomialValue (zeroCircuit (α := α)) = 0 := by
  rw [zeroCircuit, addCircuit_polynomial, oneCircuit_polynomial]
  have hchar : (1 : ZMod 2) + 1 = 0 := by decide
  simpa using congrArg
    (MvPolynomial.C : ZMod 2 →+* MvPolynomial α (ZMod 2)) hchar

theorem mulCircuit_polynomial {α : Type} (a b : F₂Circuit α) :
    polynomialValue (mulCircuit a b) = polynomialValue a * polynomialValue b := by
  simp only [polynomialValue, mulCircuit, FiniteDAG.eval, FiniteDAG.evalAt,
    OrderedProgram.run, Fin.lastCases_last]
  rw [OrderedProgram.run_append_prefix a.nodes b.nodes MvPolynomial.C MvPolynomial.X a.output,
    OrderedProgram.run_append a.nodes b.nodes MvPolynomial.C MvPolynomial.X b.output]

theorem compileExprMapped_polynomial {N τ : Type}
    (f : N ⊕ (N × N) → τ) (e : P06TwoTree.Expr N) :
    polynomialValue (compileExprMapped f e) =
      MvPolynomial.aeval (fun x => X (f x)) e.eval := by
  induction e with
  | one => simp [compileExprMapped, oneCircuit_polynomial, P06TwoTree.Expr.eval]
  | var x => simp [compileExprMapped, inputCircuit_polynomial, P06TwoTree.Expr.eval]
  | add a b ha hb =>
      simp [compileExprMapped, addCircuit_polynomial, ha, hb, P06TwoTree.Expr.eval]
  | mul a b ha hb =>
      simp [compileExprMapped, mulCircuit_polynomial, ha, hb, P06TwoTree.Expr.eval]

theorem compileExprMapped_size {N τ : Type}
    (f : N ⊕ (N × N) → τ) (e : P06TwoTree.Expr N) :
    (compileExprMapped f e).size = e.size := by
  induction e with
  | one => rfl
  | var _ => rfl
  | add a b ha hb =>
      simp [compileExprMapped, addCircuit, ha, hb, P06TwoTree.Expr.size] <;> omega
  | mul a b ha hb =>
      simp [compileExprMapped, mulCircuit, ha, hb, P06TwoTree.Expr.size] <;> omega

theorem pathCertificate_mapped_circuit {u v : N} (p : Path N u v)
    (f : N ⊕ (N × N) → α) :
    polynomialValue (compileExprMapped f (P06TwoTree.pathExpr p)) =
      MvPolynomial.aeval (fun x => X (f x)) (P06TwoTree.certificate p) ∧
    (compileExprMapped f (P06TwoTree.pathExpr p)).size ≤
      8 * P06TwoTree.pathEdges p := by
  refine ⟨?_, ?_⟩
  · rw [compileExprMapped_polynomial, P06TwoTree.pathExpr_eval]
  · rw [compileExprMapped_size]
    have hs := P06TwoTree.pathExpr_size p
    omega

theorem equalityLiftCircuit_polynomial {x y : N}
    (f : N ⊕ (N × N) → α) (forward : Path N x y) (backward : Path N y x) :
    polynomialValue (equalityLiftCircuit f forward backward) =
      MvPolynomial.aeval (fun v => X (f v))
        (P06TwoTree.equalityLift forward backward) := by
  simp [equalityLiftCircuit, addCircuit_polynomial, compileExprMapped_polynomial,
    P06TwoTree.pathExpr_eval, P06TwoTree.equalityLift, map_add]

theorem equalityLiftCircuit_size {x y : N}
    (f : N ⊕ (N × N) → α) (forward : Path N x y) (backward : Path N y x) :
    (equalityLiftCircuit f forward backward).size ≤
      8 * (P06TwoTree.pathEdges forward + P06TwoTree.pathEdges backward) + 1 := by
  simp [equalityLiftCircuit, addCircuit, compileExprMapped_size]
  have hf := P06TwoTree.pathExpr_size forward
  have hb := P06TwoTree.pathExpr_size backward
  omega

theorem booleanSlotCircuit_polynomial {x : N}
    (f : N ⊕ (N × N) → α) (p : Path N x x) :
    polynomialValue (booleanSlotCircuit f p) =
      MvPolynomial.aeval (fun v => X (f v)) (P06TwoTree.certificate p) :=
  (pathCertificate_mapped_circuit p f).1

theorem booleanSlotCircuit_size {x : N}
    (f : N ⊕ (N × N) → α) (p : Path N x x) :
    (booleanSlotCircuit f p).size ≤ 8 * P06TwoTree.pathEdges p :=
  (pathCertificate_mapped_circuit p f).2

private theorem pathEdges_pos {N : Type} {a b : N} (p : Path N a b) :
    0 < P06TwoTree.pathEdges p := by
  induction p with
  | edge => simp [P06TwoTree.pathEdges]
  | join l r hl hr =>
      simp only [P06TwoTree.pathEdges]
      omega

theorem mapPath_pathEdges {A B : Type} (f : A → B) {a b : A}
    (p : Path A a b) :
    P06TwoTree.pathEdges (P06TwoTreeCombined.mapPath f p) =
      P06TwoTree.pathEdges p := by
  induction p with
  | edge => rfl
  | join l r hl hr => simp [P06TwoTreeCombined.mapPath, P06TwoTree.pathEdges, hl, hr]

private theorem castPathEnd_pathEdges {A : Type*} {a b c : A}
    (p : P06TwoTree.Path A a b) (h : b = c) :
    P06TwoTree.pathEdges (P06DeterministicPath.castPathEnd p h) =
      P06TwoTree.pathEdges p := by
  cases h
  rfl

private theorem castPathStart_pathEdges {A : Type*} {a b c : A}
    (p : P06TwoTree.Path A b c) (h : a = b) :
    P06TwoTree.pathEdges (P06DeterministicPath.castPathStart p h) =
      P06TwoTree.pathEdges p := by
  cases h
  rfl


private theorem balancedPathBuild_pathEdges (E : Node → Node → Prop) (f : ℕ → Node) :
    ∀ (h start n : ℕ) (hn : 0 < n) (hbound : n ≤ 2 ^ h)
      (hedges : ∀ i, start ≤ i → i < start + n → E (f i) (f (i + 1))),
      P06TwoTree.pathEdges
        (P06DeterministicPath.balancedPathBuild E f h start n hn hbound hedges) = n := by
  intro h
  induction h with
  | zero =>
      intro start n hn hbound hedges
      have hn1 : n = 1 := by simp at hbound; omega
      subst n
      simp [P06DeterministicPath.balancedPathBuild, P06TwoTree.pathEdges]
  | succ h ih =>
      intro start n hn hbound hedges
      by_cases hsmall : n ≤ 2 ^ h
      · have hpath : P06DeterministicPath.balancedPathBuild E f (h + 1) start n hn
            hbound hedges =
            P06DeterministicPath.balancedPathBuild E f h start n hn hsmall hedges := by
          simp [P06DeterministicPath.balancedPathBuild, hsmall]
        rw [hpath]
        exact ih start n hn hsmall hedges
      · let m := 2 ^ h
        have hm : 0 < m := by dsimp [m]; exact pow_pos (by decide : 0 < (2 : ℕ)) h
        have hpow : 2 ^ (h + 1) = m + m := by simp [m, pow_succ, Nat.mul_two]
        have hrest : 0 < n - m ∧ n - m ≤ 2 ^ h := by
          rw [hpow] at hbound
          constructor <;> dsimp [m] at * <;> omega
        let l := P06DeterministicPath.balancedPathBuild E f h start m hm
          (by simp [m]) (fun i hi hj => hedges i hi (by omega))
        let r := P06DeterministicPath.balancedPathBuild E f h (start + m) (n - m)
          hrest.1 hrest.2 (fun i hi hj => hedges i (by omega) (by omega))
        have hend : start + m + (n - m) = start + n := by omega
        have hEnd : f (start + m + (n - m)) = f (start + n) := congrArg f hend
        have hpath : P06DeterministicPath.balancedPathBuild E f (h + 1) start n hn
            hbound hedges = P06DeterministicPath.castPathEnd (Path.join l r) hEnd := by
          simp [P06DeterministicPath.balancedPathBuild, hsmall, l, r, m]
        rw [hpath, castPathEnd_pathEdges, P06TwoTree.pathEdges]
        rw [ih start m hm (by simp [m]) (fun i hi hj => hedges i hi (by omega))]
        rw [ih (start + m) (n - m) hrest.1 hrest.2
          (fun i hi hj => hedges i (by omega) (by omega))]
        omega

theorem balancedLeafPath_height_uses (k : ℕ) (p q : List Bool)
    (hp : p.length = k) (hq : q.length = k) (hk : 0 < k) :
    P06TwoTree.UsesEdges (P06TwinGraph.Edge k) (balancedLeafPath k p q hp hq hk) ∧
      P06TwoTree.height (balancedLeafPath k p q hp hq hk) ≤ Nat.clog 2 (2 * k + 1) := by
  unfold balancedLeafPath P06DeterministicPath.deterministicLeafPath
  let f := P06DeterministicPath.leafRouteNodeFromList k p q
  have hroute (i : ℕ) (hi : i < 2 * k + 1) :
      P06TwinGraph.Edge k (f i) (f (i + 1)) := by
    simpa [f, P06DeterministicPath.leafRouteNodeFromList_eq] using
      P06DeterministicPath.leafRouteNode_edge hp hq hk i hi
  let raw := P06DeterministicPath.balancedPathBuild (P06TwinGraph.Edge k) f
    (Nat.clog 2 (2 * k + 1)) 0 (2 * k + 1) (by omega)
    (Nat.le_pow_clog (by decide) (2 * k + 1))
    (fun i _ hi => hroute i (by omega))
  have hspec := P06DeterministicPath.balancedPathBuild_spec
    (P06TwinGraph.Edge k) f (Nat.clog 2 (2 * k + 1)) 0 (2 * k + 1)
    (by omega) (Nat.le_pow_clog (by decide) (2 * k + 1))
    (fun i _ hi => hroute i (by omega))
  have hstart : f 0 = .leaf p := by
    simp [f, P06DeterministicPath.leafRouteNodeFromList_eq,
      P06DeterministicPath.leafRouteNode]
  have hend : f (0 + (2 * k + 1)) = .leaf q := by
    have hneq : 2 * k + 1 ≠ 0 := by omega
    have hnotup : ¬ (2 * k + 1 ≤ k) := by omega
    have hnotdown : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    simp [f, P06DeterministicPath.leafRouteNodeFromList_eq,
      P06DeterministicPath.leafRouteNode, hneq, hnotup, hnotdown]
  constructor
  · simpa [P06DeterministicPath.castPathEnd_uses,
      P06DeterministicPath.castPathStart_uses, raw] using hspec.2
  · simpa [P06DeterministicPath.castPathEnd_height,
      P06DeterministicPath.castPathStart_height, raw] using hspec.1

theorem balancedLeafPath_edges (k : ℕ) (p q : List Bool)
    (hp : p.length = k) (hq : q.length = k) (hk : 0 < k) :
    P06TwoTree.pathEdges (balancedLeafPath k p q hp hq hk) = 2 * k + 1 := by
  unfold balancedLeafPath P06DeterministicPath.deterministicLeafPath
  let f := P06DeterministicPath.leafRouteNodeFromList k p q
  have hroute (i : ℕ) (hi : i < 2 * k + 1) :
      P06TwinGraph.Edge k (f i) (f (i + 1)) := by
    simpa [f, P06DeterministicPath.leafRouteNodeFromList_eq] using
      P06DeterministicPath.leafRouteNode_edge hp hq hk i hi
  let raw := P06DeterministicPath.balancedPathBuild (P06TwinGraph.Edge k) f
    (Nat.clog 2 (2 * k + 1)) 0 (2 * k + 1) (by omega)
    (Nat.le_pow_clog (by decide) (2 * k + 1))
    (fun i _ hi => hroute i (by omega))
  have hstart : f 0 = .leaf p := by
    simp [f, P06DeterministicPath.leafRouteNodeFromList_eq,
      P06DeterministicPath.leafRouteNode]
  have hend : f (0 + (2 * k + 1)) = .leaf q := by
    have hneq : 2 * k + 1 ≠ 0 := by omega
    have hnotup : ¬ (2 * k + 1 ≤ k) := by omega
    have hnotdown : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    simp [f, P06DeterministicPath.leafRouteNodeFromList_eq,
      P06DeterministicPath.leafRouteNode, hneq, hnotup, hnotdown]
  simpa [castPathEnd_pathEdges, castPathStart_pathEdges, raw] using
    (balancedPathBuild_pathEdges (P06TwinGraph.Edge k) f
      (Nat.clog 2 (2 * k + 1)) 0 (2 * k + 1) (by omega)
      (Nat.le_pow_clog (by decide) (2 * k + 1))
      (fun i _ hi => hroute i (by omega)))


theorem sourceFactorCircuit_polynomial {N τ : Type}
    (f : ClauseVars N → τ)
    (active : Bool) (v : N) (sign : Bool) :
    polynomialValue (sourceFactorCircuit f active v sign) =
      MvPolynomial.aeval (fun x => X (f x))
        (P06TwoTreeMask.maskedSourceFactor active v sign) := by
  cases active <;> cases sign <;>
    simp [sourceFactorCircuit, inputCircuit_polynomial, oneCircuit_polynomial,
      addCircuit_polynomial, P06TwoTreeMask.maskedSourceFactor,
      P06TwoTreeClause.sourceLiteral]

theorem mul3Circuit_polynomial {α : Type} (a b c : F₂Circuit α) :
    polynomialValue (mul3Circuit a b c) =
      polynomialValue a * polynomialValue b * polynomialValue c := by
  simp [mul3Circuit, mulCircuit_polynomial, mul_assoc]

private theorem embeddedPath_aeval {N τ : Type}
    (f : ClauseVars N → τ) (p : P06TwoTree.Source N) :
    MvPolynomial.aeval (fun v => (X (f (.inl v)) : MvPolynomial τ (ZMod 2))) p =
      MvPolynomial.aeval (fun v => (X (f v) : MvPolynomial τ (ZMod 2)))
        (P06TwoTreeClause.embed p) := by
  change MvPolynomial.aeval
      ((fun v : ClauseVars N => (X (f v) : MvPolynomial τ (ZMod 2))) ∘ Sum.inl) p =
    MvPolynomial.aeval (fun v : ClauseVars N => (X (f v) : MvPolynomial τ (ZMod 2)))
      (MvPolynomial.rename Sum.inl p)
  exact (MvPolynomial.aeval_rename Sum.inl
    (fun v : ClauseVars N => (X (f v) : MvPolynomial τ (ZMod 2))) p).symm

theorem maskedClauseLiftCircuit_polynomial {N τ : Type}
    (f : ClauseVars N → τ)
    (old clone : Fin 3 → N) (active sign : Fin 3 → Bool)
    (Hpoly : Fin 3 → P06TwoTree.Source N)
    (H : Fin 3 → F₂Circuit τ)
    (hH : ∀ i, polynomialValue (H i) =
      MvPolynomial.aeval (fun v => X (f (.inl v))) (Hpoly i)) :
    polynomialValue (maskedClauseLiftCircuit f old clone active sign H) =
      MvPolynomial.aeval (fun v => X (f v))
        (P06TwoTreeMask.maskedClauseLift old clone active sign Hpoly) := by
  have hH' (i : Fin 3) :
      polynomialValue (H i) =
        MvPolynomial.aeval (fun v => X (f v))
          (P06TwoTreeClause.embed (Hpoly i)) :=
    (hH i).trans (embeddedPath_aeval f (Hpoly i))
  simp only [maskedClauseLiftCircuit, addCircuit_polynomial, mul3Circuit_polynomial,
    inputCircuit_polynomial, sourceFactorCircuit_polynomial, hH']
  simp only [P06TwoTreeMask.maskedClauseLift, map_add, map_mul,
    MvPolynomial.aeval_X]

theorem maskedClauseLiftCircuit_size {N τ : Type}
    (f : ClauseVars N → τ)
    (old clone : Fin 3 → N) (active sign : Fin 3 → Bool)
    (H : Fin 3 → F₂Circuit τ) :
    (maskedClauseLiftCircuit f old clone active sign H).size ≤
      (H 0).size + (H 1).size + (H 2).size + 28 := by
  have hfactor (i : Fin 3) (v : N) :
      (sourceFactorCircuit f (active i) v (sign i)).size ≤ 3 := by
    cases active i <;> cases sign i <;> simp [sourceFactorCircuit, addCircuit, oneCircuit,
      inputCircuit]
  simp [maskedClauseLiftCircuit, mul3Circuit, addCircuit, mulCircuit, inputCircuit]
  have := hfactor 0 (old 0)
  have := hfactor 1 (old 1)
  have := hfactor 1 (clone 1)
  have := hfactor 2 (clone 2)
  have := hfactor 0 (old 0)
  have := hfactor 1 (old 1)
  have := hfactor 2 (clone 2)
  omega

theorem maskedClausePathsCircuit_polynomial {N τ : Type}
    (f : ClauseVars N → τ) (old clone : Fin 3 → N)
    (active sign : Fin 3 → Bool)
    (forward : ∀ i, Path N (old i) (clone i))
    (backward : ∀ i, Path N (clone i) (old i)) :
    polynomialValue (maskedClausePathsCircuit f old clone active sign forward backward) =
      MvPolynomial.aeval (fun v => X (f v))
        (P06TwoTreeMask.maskedClauseLift old clone active sign
          (fun i => if active i then
            P06TwoTree.equalityLift (forward i) (backward i) else 0)) := by
  apply maskedClauseLiftCircuit_polynomial
  intro i
  by_cases ha : active i
  · simp [ha]
    exact equalityLiftCircuit_polynomial (fun v => f (.inl v))
      (forward i) (backward i)
  · simp [ha, zeroCircuit_polynomial]

theorem maskedClausePathsCircuit_size {N τ : Type}
    (f : ClauseVars N → τ) (old clone : Fin 3 → N)
    (active sign : Fin 3 → Bool)
    (forward : ∀ i, Path N (old i) (clone i))
    (backward : ∀ i, Path N (clone i) (old i)) :
    (maskedClausePathsCircuit f old clone active sign forward backward).size ≤
      (8 * (P06TwoTree.pathEdges (forward 0) +
        P06TwoTree.pathEdges (backward 0)) + 1) +
      (8 * (P06TwoTree.pathEdges (forward 1) +
        P06TwoTree.pathEdges (backward 1)) + 1) +
      (8 * (P06TwoTree.pathEdges (forward 2) +
        P06TwoTree.pathEdges (backward 2)) + 1) + 28 := by
  have h0 := equalityLiftCircuit_size (fun v => f (.inl v))
    (forward 0) (backward 0)
  have h1 := equalityLiftCircuit_size (fun v => f (.inl v))
    (forward 1) (backward 1)
  have h2 := equalityLiftCircuit_size (fun v => f (.inl v))
    (forward 2) (backward 2)
  have h0' : (if active 0 then
      (equalityLiftCircuit (fun v => f (.inl v))
        (forward 0) (backward 0)).size else (zeroCircuit : F₂Circuit τ).size) ≤
      8 * (P06TwoTree.pathEdges (forward 0) +
        P06TwoTree.pathEdges (backward 0)) + 1 := by
    split
    · exact h0
    · have hp := pathEdges_pos (forward 0)
      have hq := pathEdges_pos (backward 0)
      simp [zeroCircuit, addCircuit, oneCircuit]
      omega
  have h1' : (if active 1 then
      (equalityLiftCircuit (fun v => f (.inl v))
        (forward 1) (backward 1)).size else (zeroCircuit : F₂Circuit τ).size) ≤
      8 * (P06TwoTree.pathEdges (forward 1) +
        P06TwoTree.pathEdges (backward 1)) + 1 := by
    split
    · exact h1
    · have hp := pathEdges_pos (forward 1)
      have hq := pathEdges_pos (backward 1)
      simp [zeroCircuit, addCircuit, oneCircuit]
      omega
  have h2' : (if active 2 then
      (equalityLiftCircuit (fun v => f (.inl v))
        (forward 2) (backward 2)).size else (zeroCircuit : F₂Circuit τ).size) ≤
      8 * (P06TwoTree.pathEdges (forward 2) +
        P06TwoTree.pathEdges (backward 2)) + 1 := by
    split
    · exact h2
    · have hp := pathEdges_pos (forward 2)
      have hq := pathEdges_pos (backward 2)
      simp [zeroCircuit, addCircuit, oneCircuit]
      omega
  change (maskedClauseLiftCircuit f old clone active sign
    (fun i => if active i then equalityLiftCircuit (fun v => f (.inl v))
      (forward i) (backward i) else zeroCircuit)).size ≤ _
  calc
    _ ≤ (if active 0 then (equalityLiftCircuit (fun v => f (.inl v))
          (forward 0) (backward 0)).size else (zeroCircuit : F₂Circuit τ).size) +
        (if active 1 then (equalityLiftCircuit (fun v => f (.inl v))
          (forward 1) (backward 1)).size else (zeroCircuit : F₂Circuit τ).size) +
        (if active 2 then (equalityLiftCircuit (fun v => f (.inl v))
          (forward 2) (backward 2)).size else (zeroCircuit : F₂Circuit τ).size) + 28 :=
      by
        have hsize := maskedClauseLiftCircuit_size f old clone active sign
          (fun i => if active i then
            equalityLiftCircuit (fun v => f (.inl v)) (forward i) (backward i)
            else zeroCircuit)
        cases h0 : active 0 <;> cases h1 : active 1 <;> cases h2 : active 2 <;>
          simpa [h0, h1, h2] using hsize
    _ ≤ _ := by omega


theorem concreteBooleanSlot_polynomial {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (kind : Fin m → Fin n ⊕ Fin c)
    (booleanPath : ∀ i, Path (Fin n × Node) (representative i) (representative i))
    (old clone : Fin c → Fin 3 → Fin n × Node)
    (active sign : Fin c → Fin 3 → Bool)
    (forward : ∀ j i, Path (Fin n × Node) (old j i) (clone j i))
    (backward : ∀ j i, Path (Fin n × Node) (clone j i) (old j i))
    (j : Fin m) (i : Fin n) (hk : kind j = .inl i) :
    polynomialValue
      (concretePathSlotCircuits representative kind booleanPath old clone active sign
        forward backward j) =
      MvPolynomial.aeval (fun v => X (globalPathVariable v))
        (P06TwoTree.certificate (booleanPath i)) := by
  simp [concretePathSlotCircuits, hk, booleanSlotCircuit_polynomial]

theorem concreteMaskedClauseSlot_polynomial {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (kind : Fin m → Fin n ⊕ Fin c)
    (booleanPath : ∀ i, Path (Fin n × Node) (representative i) (representative i))
    (old clone : Fin c → Fin 3 → Fin n × Node)
    (active sign : Fin c → Fin 3 → Bool)
    (forward : ∀ j i, Path (Fin n × Node) (old j i) (clone j i))
    (backward : ∀ j i, Path (Fin n × Node) (clone j i) (old j i))
    (j : Fin m) (k : Fin c) (hk : kind j = .inr k) :
    polynomialValue
      (concretePathSlotCircuits representative kind booleanPath old clone active sign
        forward backward j) =
      MvPolynomial.aeval (fun v => X (globalClauseVariable k v))
        (P06TwoTreeMask.maskedClauseLift (old k) (clone k) (active k) (sign k)
          (fun i => if active k i then
            P06TwoTree.equalityLift (forward k i) (backward k i) else 0)) := by
  simp [concretePathSlotCircuits, hk, maskedClausePathsCircuit_polynomial]

theorem concretePathSlotCircuits_bounds {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (kind : Fin m → Fin n ⊕ Fin c)
    (booleanPath : ∀ i, Path (Fin n × Node) (representative i) (representative i))
    (old clone : Fin c → Fin 3 → Fin n × Node)
    (active sign : Fin c → Fin 3 → Bool)
    (forward : ∀ j i, Path (Fin n × Node) (old j i) (clone j i))
    (backward : ∀ j i, Path (Fin n × Node) (clone j i) (old j i))
    (j : Fin m) :
    (∀ i, kind j = .inl i →
      (concretePathSlotCircuits representative kind booleanPath old clone active sign
        forward backward j).size ≤ 8 * P06TwoTree.pathEdges (booleanPath i)) ∧
    (∀ k, kind j = .inr k →
      (concretePathSlotCircuits representative kind booleanPath old clone active sign
        forward backward j).size ≤
        (8 * (P06TwoTree.pathEdges (forward k 0) +
          P06TwoTree.pathEdges (backward k 0)) + 1) +
        (8 * (P06TwoTree.pathEdges (forward k 1) +
          P06TwoTree.pathEdges (backward k 1)) + 1) +
        (8 * (P06TwoTree.pathEdges (forward k 2) +
          P06TwoTree.pathEdges (backward k 2)) + 1) + 28) := by
  constructor
  · intro i hi
    simpa [concretePathSlotCircuits, hi] using booleanSlotCircuit_size
      globalPathVariable (booleanPath i)
  · intro k hk
    simpa [concretePathSlotCircuits, hk] using maskedClausePathsCircuit_size
      (globalClauseVariable k) (old k) (clone k) (active k) (sign k)
      (forward k) (backward k)

private theorem inputFamilyNodeCount {α : Type} {n : ℕ}
    (r : Fin n → α) :
    familyNodeCount n (fun i => inputCircuit (r i)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [familyNodeCount, ih]
      simp [inputCircuit]

theorem automaticPathSlotCircuit_size_bound {n c m : ℕ}
    (depth : Fin n → ℕ) (representative : Fin n → List Bool)
    (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool)
    (hrep : ∀ i, (representative i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i)
    (K : ℕ) (hK : ∀ i, depth i ≤ K) (j : Fin m) :
    (automaticPathSlotCircuits depth representative kind vars clone active sign
      hrep hclone hdepth j).size ≤ 96 * K + 79 := by
  let repNode : Fin n → Fin n × Node := fun i => (i, .leaf (representative i))
  let booleanPath : ∀ i, Path (Fin n × Node) (repNode i) (repNode i) :=
    fun i => P06TwoTreeCombined.mapPath (fun v => (i, v))
      (balancedLeafPath (depth i) (representative i) (representative i)
        (hrep i) (hrep i) (hdepth i))
  let oldNode : Fin c → Fin 3 → Fin n × Node := fun k i =>
    (vars k i, .leaf (representative (vars k i)))
  let cloneNode : Fin c → Fin 3 → Fin n × Node := fun k i =>
    (vars k i, .leaf (clone k i))
  let forward : ∀ k i, Path (Fin n × Node) (oldNode k i) (cloneNode k i) :=
    fun k i => P06TwoTreeCombined.mapPath (fun v => (vars k i, v))
      (balancedLeafPath (depth (vars k i)) (representative (vars k i)) (clone k i)
        (hrep (vars k i)) (hclone k i) (hdepth (vars k i)))
  let backward : ∀ k i, Path (Fin n × Node) (cloneNode k i) (oldNode k i) :=
    fun k i => P06TwoTreeCombined.mapPath (fun v => (vars k i, v))
      (balancedLeafPath (depth (vars k i)) (clone k i) (representative (vars k i))
        (hclone k i) (hrep (vars k i)) (hdepth (vars k i)))
  change (concretePathSlotCircuits repNode kind booleanPath oldNode cloneNode
    active sign forward backward j).size ≤ 96 * K + 79
  have hb := concretePathSlotCircuits_bounds repNode kind booleanPath oldNode cloneNode
    active sign forward backward j
  cases hkind : kind j with
  | inl i =>
      have hs := hb.1 i hkind
      have hki := hK i
      have hcount : P06TwoTree.pathEdges (booleanPath i) = 2 * depth i + 1 := by
        simp [booleanPath, mapPath_pathEdges,
          balancedLeafPath_edges]
      rw [hcount] at hs
      omega
  | inr k =>
      have hs := hb.2 k hkind
      have hcount (i : Fin 3) :
          P06TwoTree.pathEdges (forward k i) = 2 * depth (vars k i) + 1 := by
        simp [forward, mapPath_pathEdges, balancedLeafPath_edges]
      have hback (i : Fin 3) :
          P06TwoTree.pathEdges (backward k i) = 2 * depth (vars k i) + 1 := by
        simp [backward, mapPath_pathEdges, balancedLeafPath_edges]
      simp only [hcount, hback] at hs
      have hk0 := hK (vars k 0)
      have hk1 := hK (vars k 1)
      have hk2 := hK (vars k 2)
      omega

private theorem familyNodeCount_le_uniform {τ C : Type} {m : ℕ}
    (family : Fin m → FiniteDAG τ C) (B : ℕ)
    (hfamily : ∀ i, (family i).size ≤ B) :
    familyNodeCount m family ≤ m * B := by
  induction m with
  | zero => simp [familyNodeCount]
  | succ m ih =>
      simp only [familyNodeCount]
      have hprev := ih (fun i => family i.castSucc)
        (fun i => hfamily i.castSucc)
      have hlast := hfamily (Fin.last m)
      simpa [Nat.succ_mul] using Nat.add_le_add hprev hlast

/-- Polynomial certificate substitution used by the full certificate module. -/
def certificateTranslate {n m : ℕ} {α β : Type}
    (repr : Fin n → α) (slots : Fin m → MvPolynomial (α ⊕ β) (ZMod 2))
    (certificate : MvPolynomial (Fin n ⊕ Fin m) (ZMod 2)) :
    MvPolynomial (α ⊕ β) (ZMod 2) :=
  MvPolynomial.aeval
    (Sum.elim (fun i => X (Sum.inl (repr i))) slots) certificate

/-- Given the source certificate DAG and one circuit for each concrete slot
polynomial, sharing compilation proves the exact whole-polynomial substitution. -/
theorem translate_source_circuit {n m : ℕ} {α β : Type}
    (repr : Fin n → α) (slots : Fin m → F₂Circuit (α ⊕ β))
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    polynomialValue
      (substituteSumFamily
        (Sum.elim (fun i => inputCircuit (Sum.inl (repr i))) slots) source) =
      certificateTranslate repr (fun j => polynomialValue (slots j))
        (polynomialValue source) := by
  rw [substituteSumFamily_aeval]
  have hf :
      (fun i => polynomialValue
        (Sum.elim (fun i => inputCircuit (Sum.inl (repr i))) slots i)) =
      Sum.elim (fun i => X (Sum.inl (repr i)))
        (fun j => polynomialValue (slots j)) := by
    funext i
    cases i with
    | inl j => simp [inputCircuit_polynomial]
    | inr j => rfl
  exact congrArg (fun f => MvPolynomial.aeval f (polynomialValue source)) hf

/-- The path-built Boolean/clause slot circuits now feed the shared full
substitution constructor; the resulting polynomial is the actual aeval
translation of the source certificate. -/
theorem concretePathSubstitution_aeval {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (kind : Fin m → Fin n ⊕ Fin c)
    (booleanPath : ∀ i, Path (Fin n × Node) (representative i) (representative i))
    (old clone : Fin c → Fin 3 → Fin n × Node)
    (active sign : Fin c → Fin 3 → Bool)
    (forward : ∀ j i, Path (Fin n × Node) (old j i) (clone j i))
    (backward : ∀ j i, Path (Fin n × Node) (clone j i) (old j i))
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    polynomialValue (substituteSumFamily
      (pathReplacementFamily representative
        (concretePathSlotCircuits representative kind booleanPath old clone active sign
          forward backward)) source) =
      certificateTranslate representative
        (fun j => polynomialValue
          (concretePathSlotCircuits representative kind booleanPath old clone active sign
            forward backward j))
        (polynomialValue source) := by
  exact translate_source_circuit representative
    (concretePathSlotCircuits representative kind booleanPath old clone active sign
      forward backward) source

theorem concretePathSubstitution_size {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (kind : Fin m → Fin n ⊕ Fin c)
    (booleanPath : ∀ i, Path (Fin n × Node) (representative i) (representative i))
    (old clone : Fin c → Fin 3 → Fin n × Node)
    (active sign : Fin c → Fin 3 → Bool)
    (forward : ∀ j i, Path (Fin n × Node) (old j i) (clone j i))
    (backward : ∀ j i, Path (Fin n × Node) (clone j i) (old j i))
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    (substituteSumFamily
      (pathReplacementFamily representative
        (concretePathSlotCircuits representative kind booleanPath old clone active sign
          forward backward)) source).size =
      source.size + n +
        familyNodeCount m
          (concretePathSlotCircuits representative kind booleanPath old clone active sign
            forward backward) := by
  rw [substituteSumFamily_size]
  change source.size +
      sumFamilyNodeCount (Sum.elim
        (fun i => inputCircuit (.inl (representative i)))
        (concretePathSlotCircuits representative kind booleanPath old clone active sign
          forward backward)) =
    source.size + n +
      familyNodeCount m
        (concretePathSlotCircuits representative kind booleanPath old clone active sign
          forward backward)
  rw [sumFamilyNodeCount]
  simp [inputFamilyNodeCount, Nat.add_assoc]

theorem automaticTwoTreeSubstitution_aeval {n c m : ℕ}
    (depth : Fin n → ℕ) (representative : Fin n → List Bool)
    (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool)
    (hrep : ∀ i, (representative i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i)
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    polynomialValue (substituteSumFamily
      (pathReplacementFamily
        (fun i => (i, .leaf (representative i)))
        (automaticPathSlotCircuits depth representative kind vars clone active sign
          hrep hclone hdepth)) source) =
      certificateTranslate (fun i => (i, .leaf (representative i)))
        (fun j => polynomialValue
          (automaticPathSlotCircuits depth representative kind vars clone active sign
            hrep hclone hdepth j))
        (polynomialValue source) := by
  exact translate_source_circuit (fun i => (i, .leaf (representative i)))
    (automaticPathSlotCircuits depth representative kind vars clone active sign
      hrep hclone hdepth) source

theorem automaticTwoTreeSubstitution_size {n c m : ℕ}
    (depth : Fin n → ℕ) (representative : Fin n → List Bool)
    (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool)
    (hrep : ∀ i, (representative i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i)
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    (substituteSumFamily
      (pathReplacementFamily
        (fun i => (i, .leaf (representative i)))
        (automaticPathSlotCircuits depth representative kind vars clone active sign
          hrep hclone hdepth)) source).size =
      source.size + n +
        familyNodeCount m
          (automaticPathSlotCircuits depth representative kind vars clone active sign
            hrep hclone hdepth) := by
  rw [substituteSumFamily_size]
  change source.size +
      sumFamilyNodeCount (Sum.elim
        (fun i => inputCircuit (.inl (i, .leaf (representative i))))
        (automaticPathSlotCircuits depth representative kind vars clone active sign
          hrep hclone hdepth)) =
    source.size + n +
      familyNodeCount m
        (automaticPathSlotCircuits depth representative kind vars clone active sign
          hrep hclone hdepth)
  rw [sumFamilyNodeCount]
  simp [inputFamilyNodeCount, Nat.add_assoc]


theorem automaticTwoTreeSubstitution_size_bound {n c m : ℕ}
    (depth : Fin n → ℕ) (representative : Fin n → List Bool)
    (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool)
    (hrep : ∀ i, (representative i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i)
    (K : ℕ) (hK : ∀ i, depth i ≤ K)
    (source : F₂Circuit (Fin n ⊕ Fin m)) :
    (substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (representative i)))
        (automaticPathSlotCircuits depth representative kind vars clone active sign
          hrep hclone hdepth)) source).size ≤ source.size + n + m * (96 * K + 79) := by
  rw [automaticTwoTreeSubstitution_size depth representative kind vars clone active sign
    hrep hclone hdepth source]
  apply Nat.add_le_add_left
  exact familyNodeCount_le_uniform
    (automaticPathSlotCircuits depth representative kind vars clone active sign
      hrep hclone hdepth)
    (96 * K + 79)
    (fun j => automaticPathSlotCircuit_size_bound depth representative kind vars clone active
      sign hrep hclone hdepth K hK j)

set_option maxHeartbeats 400000

theorem executablePathSlots_slot_spec {n c m : ℕ}
    (depth : Fin n → ℕ) (rep : Fin n → List Bool)
    (kind : Fin m → Fin n ⊕ Fin c) (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool) (active sign : Fin c → Fin 3 → Bool)
    (hrep : ∀ i, (rep i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i ∧ depth i ≤ P06OccurrenceBound.maxDepth depth) :
    let circuitFamily := automaticPathSlotCircuits depth rep kind vars clone active sign
      hrep hclone (fun i => (hdepth i).1)
    ∀ j, MvPolynomial.aeval P06CertificateComposition.zeroValues
        (polynomialValue (circuitFamily j)) = 0 ∧
      MvPolynomial.aeval
        (P06CertificateComposition.generatorValues
          (P06MaskedFullCertificate.maskedNewGenerator vars clone active sign))
        (polynomialValue (circuitFamily j)) =
        MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
          (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j) ∧
      P06GlobalSlots.Allowed (P06TwoTreeCombined.groupedEdge depth)
        (polynomialValue (circuitFamily j)) ∧
      P06FiniteSupport.GlobalFiniteNodes depth
        (polynomialValue (circuitFamily j)) ∧
      (polynomialValue (circuitFamily j)).totalDegree ≤
        Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 3 := by
  classical
  let repNode : Fin n → Fin n × Node := fun i => (i, .leaf (rep i))
  let booleanPath : ∀ i, Path (Fin n × Node) (repNode i) (repNode i) :=
    fun i => P06TwoTreeCombined.mapPath (fun v => (i, v))
      (balancedLeafPath (depth i) (rep i) (rep i) (hrep i) (hrep i) (hdepth i).1)
  let oldNode : Fin c → Fin 3 → Fin n × Node := fun k i =>
    (vars k i, .leaf (rep (vars k i)))
  let cloneNode : Fin c → Fin 3 → Fin n × Node := fun k i =>
    (vars k i, .leaf (clone k i))
  let forward : ∀ k i, Path (Fin n × Node) (oldNode k i) (cloneNode k i) :=
    fun k i => P06TwoTreeCombined.mapPath (fun v => (vars k i, v))
      (balancedLeafPath (depth (vars k i)) (rep (vars k i)) (clone k i)
        (hrep (vars k i)) (hclone k i) (hdepth (vars k i)).1)
  let backward : ∀ k i, Path (Fin n × Node) (cloneNode k i) (oldNode k i) :=
    fun k i => P06TwoTreeCombined.mapPath (fun v => (vars k i, v))
      (balancedLeafPath (depth (vars k i)) (clone k i) (rep (vars k i))
        (hclone k i) (hrep (vars k i)) (hdepth (vars k i)).1)
  have hboolUse (i : Fin n) :
      P06TwoTree.UsesEdges (P06TwoTreeCombined.groupedEdge depth) (booleanPath i) := by
    apply P06TwoTreeCombined.mapPath_uses (fun v => (i, v))
      (P06TwinGraph.Edge (depth i)) (P06TwoTreeCombined.groupedEdge depth)
      (fun _ _ h => ⟨rfl, h⟩)
    exact (balancedLeafPath_height_uses (depth i) (rep i) (rep i)
      (hrep i) (hrep i) (hdepth i).1).1
  have hforwardUse (k : Fin c) (i : Fin 3) :
      P06TwoTree.UsesEdges (P06TwoTreeCombined.groupedEdge depth) (forward k i) := by
    apply P06TwoTreeCombined.mapPath_uses (fun v => (vars k i, v))
      (P06TwinGraph.Edge (depth (vars k i))) (P06TwoTreeCombined.groupedEdge depth)
      (fun _ _ h => ⟨rfl, h⟩)
    exact (balancedLeafPath_height_uses (depth (vars k i))
      (rep (vars k i)) (clone k i) (hrep (vars k i)) (hclone k i)
      (hdepth (vars k i)).1).1
  have hbackwardUse (k : Fin c) (i : Fin 3) :
      P06TwoTree.UsesEdges (P06TwoTreeCombined.groupedEdge depth) (backward k i) := by
    apply P06TwoTreeCombined.mapPath_uses (fun v => (vars k i, v))
      (P06TwinGraph.Edge (depth (vars k i))) (P06TwoTreeCombined.groupedEdge depth)
      (fun _ _ h => ⟨rfl, h⟩)
    exact (balancedLeafPath_height_uses (depth (vars k i))
      (clone k i) (rep (vars k i)) (hclone k i) (hrep (vars k i))
      (hdepth (vars k i)).1).1
  let slots := concretePathSlotCircuits repNode kind booleanPath oldNode cloneNode
    active sign forward backward
  intro circuitFamily
  intro j
  change MvPolynomial.aeval P06CertificateComposition.zeroValues
      (polynomialValue (slots j)) = 0 ∧
    MvPolynomial.aeval
      (P06CertificateComposition.generatorValues
        (P06MaskedFullCertificate.maskedNewGenerator vars clone active sign))
      (polynomialValue (slots j)) =
        MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
          (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j) ∧
    P06GlobalSlots.Allowed (P06TwoTreeCombined.groupedEdge depth) (polynomialValue (slots j)) ∧
    P06FiniteSupport.GlobalFiniteNodes depth (polynomialValue (slots j)) ∧
    (polynomialValue (slots j)).totalDegree ≤
      Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 3
  cases hkind : kind j with
  | inl i =>
      have hpoly := concreteBooleanSlot_polynomial repNode kind booleanPath oldNode
        cloneNode active sign forward backward j i hkind
      have hslot : polynomialValue (slots j) =
          P06GlobalSlots.embedPath (P06TwoTree.certificate (booleanPath i)) := by
        have hfun :
            (fun v : (Fin n × Node) ⊕ ((Fin n × Node) × (Fin n × Node)) =>
              (X (globalPathVariable (c := c) v) :
                MvPolynomial (GlobalPathVars (Fin n × Node) c) (ZMod 2))) =
            (fun v => (X (P06GlobalSlots.pathVariable (c := c) v) :
              MvPolynomial (GlobalPathVars (Fin n × Node) c) (ZMod 2))) := by
          funext v
          cases v <;> rfl
        rw [hfun] at hpoly
        rw [P06GlobalSlots.embedPath, MvPolynomial.rename_eq_aeval]
        exact hpoly
      have hheight : P06TwoTree.height (booleanPath i) ≤
          Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) := by
        have hh' : P06TwoTree.height (booleanPath i) ≤ Nat.clog 2 (2 * depth i + 1) := by
          simpa [booleanPath, P06TwoTreeCombined.mapPath_height] using
            (balancedLeafPath_height_uses (depth i) (rep i) (rep i)
              (hrep i) (hrep i) (hdepth i).1).2
        have hi : depth i ≤ P06OccurrenceBound.maxDepth depth := by
          simpa [P06OccurrenceBound.maxDepth] using
            (Finset.le_sup (f := depth) (Finset.mem_univ i))
        have hclog := Nat.clog_monotone 2
          (show 2 * depth i + 1 ≤ 2 * P06OccurrenceBound.maxDepth depth + 1 by omega)
        exact hh'.trans hclog
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hslot]
        exact (P06GlobalSlots.embedPath_zero
          (P06TwoTree.certificate (booleanPath i))).trans
            (P06TwoTree.certificate_zero (booleanPath i))
      · rw [hslot]
        have hnew :
            P06CertificateComposition.generatorValues
                (P06MaskedFullCertificate.maskedNewGenerator vars clone active sign) =
              P06GlobalSlots.globalValues
                (P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign) := by
          funext v
          cases v with
          | inl x => rfl
          | inr w => cases w <;> rfl
        rw [hnew, P06GlobalSlots.embedPath_values]
        calc
          MvPolynomial.aeval P06TwoTree.edgeValues
              (P06TwoTree.certificate (booleanPath i)) =
              X (repNode i) * (1 + X (repNode i)) :=
            P06TwoTree.certificate_edge_substitution (booleanPath i)
          _ = MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
              (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j) := by
            simp [P06MaskedFullCertificate.maskedOldGenerator, hkind,
              P06MaskedFullCertificate.representative, repNode]
      · rw [hslot]
        apply P06GlobalSlots.embedPath_allowed
        exact P06TwoTree.certificate_uses_only_edges
          (P06TwoTreeCombined.groupedEdge depth) (booleanPath i) (hboolUse i)
      · rw [hslot]
        apply P06FiniteSupport.embed_path_finite_nodes
        exact P06FiniteSupport.path_certificate_global_nodes depth
          (booleanPath i) (hboolUse i)
      · rw [hslot]
        have hd := P06TwoTree.certificate_degree (booleanPath i)
        exact (P06GlobalSlots.embedPath_degree (c := c) _).trans
          (hd.trans (by omega))
  | inr k =>
      have hpoly := concreteMaskedClauseSlot_polynomial repNode kind booleanPath oldNode
        cloneNode active sign forward backward j k hkind
      let H : Fin 3 → P06TwoTree.Source (Fin n × Node) := fun q =>
        if active k q then P06TwoTree.equalityLift (forward k q) (backward k q) else 0
      have hslot : polynomialValue (slots j) =
          P06GlobalSlots.embedClause k
            (P06TwoTreeMask.maskedClauseLift (oldNode k) (cloneNode k)
              (active k) (sign k) H) := by
        have hfun :
            (fun v : ClauseVars (Fin n × Node) =>
              (X (globalClauseVariable k v) :
                MvPolynomial (GlobalPathVars (Fin n × Node) c) (ZMod 2))) =
            (fun v => (X (P06GlobalSlots.clauseVariableAt k v) :
              MvPolynomial (GlobalPathVars (Fin n × Node) c) (ZMod 2))) := by
          funext v
          cases v with
          | inl w => cases w <;> rfl
          | inr u => cases u; rfl
        rw [hfun] at hpoly
        rw [P06GlobalSlots.embedClause, MvPolynomial.rename_eq_aeval]
        exact hpoly
      have hHzero : ∀ q, MvPolynomial.aeval P06TwoTree.zeroValues (H q) = 0 := by
        intro q
        by_cases ha : active k q
        · simpa [MvPolynomial.aeval_eq_bind₁, H, ha] using
            P06TwoTree.equalityLift_zero (forward k q) (backward k q)
        · simp [H, ha, P06TwoTree.zeroValues]
      have hHeq : ∀ q, MvPolynomial.aeval P06TwoTree.edgeValues (H q) =
          if active k q then X (oldNode k q) + X (cloneNode k q) else 0 := by
        intro q
        by_cases ha : active k q
        · simpa [MvPolynomial.aeval_eq_bind₁, H, ha] using
            P06TwoTree.equalityLift_edge_substitution (forward k q) (backward k q)
        · simp [H, ha, P06TwoTree.edgeValues]
      have hHallowed : ∀ q e, Sum.inr e ∈ (H q).vars →
          P06TwoTreeCombined.groupedEdge depth e.1 e.2 := by
        intro q e he
        by_cases ha : active k q
        · have he' : Sum.inr e ∈ (P06TwoTree.equalityLift (forward k q) (backward k q)).vars := by
            simpa [H, ha] using he
          simpa [H, ha] using
            (P06TwoTree.equalityLift_uses_only_edges
              (P06TwoTreeCombined.groupedEdge depth) (forward k q) (backward k q)
              (hforwardUse k q) (hbackwardUse k q) e he')
        · simp [H, ha] at he
      have hHfinite : ∀ q, P06FiniteSupport.SourceFiniteNodes depth (H q) := by
        intro q
        by_cases ha : active k q
        · simpa [H, ha] using P06FiniteSupport.equalityLift_finite_nodes depth
            (forward k q) (backward k q) (hforwardUse k q) (hbackwardUse k q)
        · simp [H, ha, P06FiniteSupport.SourceFiniteNodes]
      have hHdegree : ∀ q,
          (H q).totalDegree ≤ Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 1 := by
        intro q
        by_cases ha : active k q
        · have hf := P06TwoTree.equalityLift_degree (forward k q) (backward k q)
          have hhf := (balancedLeafPath_height_uses
            (depth (vars k q)) (rep (vars k q)) (clone k q)
            (hrep (vars k q)) (hclone k q) (hdepth (vars k q)).1).2
          have hhb := (balancedLeafPath_height_uses
            (depth (vars k q)) (clone k q) (rep (vars k q))
            (hclone k q) (hrep (vars k q)) (hdepth (vars k q)).1).2
          simp only [H, ha]
          dsimp [forward, backward]
          have hmax :
              max (P06TwoTree.height (forward k q)) (P06TwoTree.height (backward k q)) ≤
                Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) := by
            have hf' : P06TwoTree.height (forward k q) ≤
                Nat.clog 2 (2 * depth (vars k q) + 1) := by
              dsimp [forward]
              rw [P06TwoTreeCombined.mapPath_height]
              simpa [balancedLeafPath] using hhf
            have hb' : P06TwoTree.height (backward k q) ≤
                Nat.clog 2 (2 * depth (vars k q) + 1) := by
              dsimp [backward]
              rw [P06TwoTreeCombined.mapPath_height]
              simpa [balancedLeafPath] using hhb
            have hK := Finset.le_sup (f := depth)
              (Finset.mem_univ (vars k q))
            have hKi : depth (vars k q) ≤ P06OccurrenceBound.maxDepth depth := by
              simpa [P06OccurrenceBound.maxDepth] using hK
            have hm := Nat.clog_monotone 2
              (show 2 * depth (vars k q) + 1 ≤
                2 * P06OccurrenceBound.maxDepth depth + 1 by omega)
            exact (max_le hf' hb').trans hm
          exact hf.trans (by omega)
        · simp [H, ha]
      have hOldNodes (q : Fin 3) :
          (oldNode k q).2 ∈ nodes (depth (oldNode k q).1) := by
        apply P06TwinGraph.valid_node_in_list
        simp [oldNode, P06TwinGraph.Valid, hrep]
      have hCloneNodes (q : Fin 3) :
          (cloneNode k q).2 ∈ nodes (depth (cloneNode k q).1) := by
        apply P06TwinGraph.valid_node_in_list
        simp [cloneNode, P06TwinGraph.Valid, hclone]
      have hHclauseFinite := P06FiniteSupport.maskedClauseLift_finite_nodes depth
        (oldNode k) (cloneNode k) (active k) (sign k) H hHfinite hOldNodes hCloneNodes
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hslot]
        change MvPolynomial.aeval P06GlobalSlots.globalZero
          (P06GlobalSlots.embedClause k
            (P06TwoTreeMask.maskedClauseLift (oldNode k) (cloneNode k)
              (active k) (sign k) H)) = 0
        have hz := P06GlobalSlots.embedClause_zero k
          (P06TwoTreeMask.maskedClauseLift (oldNode k) (cloneNode k) (active k) (sign k) H)
        simpa [P06GlobalSlots.globalZero, P06CertificateComposition.zeroValues,
          P06TwoTree.zeroValues] using hz.trans
            (P06TwoTreeMask.maskedClauseLift_zero (oldNode k) (cloneNode k)
              (active k) (sign k) H hHzero)
      · rw [hslot]
        change MvPolynomial.aeval
          (P06GlobalSlots.globalValues
            (P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign))
          (P06GlobalSlots.embedClause k
            (P06TwoTreeMask.maskedClauseLift (oldNode k) (cloneNode k)
              (active k) (sign k) H)) =
          MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
            (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j)
        have hfun :
            P06GlobalSlots.globalValues
                (P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign) ∘
              P06GlobalSlots.clauseVariableAt k =
            Sum.elim P06TwoTree.edgeValues
              (fun _ => P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign k) := by
          funext v
          cases v with
          | inl w => cases w <;> rfl
          | inr u => cases u; rfl
        rw [P06GlobalSlots.embedClause, MvPolynomial.aeval_rename, hfun]
        exact clause_slot_generator_identity_check
          kind vars rep clone active sign j k hkind H hHeq
      · rw [hslot]
        apply P06GlobalSlots.embedClause_allowed
        exact P06TwoTreeMask.maskedClauseLift_allowed
          (P06TwoTreeCombined.groupedEdge depth) (oldNode k) (cloneNode k)
          (active k) (sign k) H hHallowed
      · rw [hslot]
        exact P06FiniteSupport.embed_global_clause_finite_nodes depth k _ hHclauseFinite
      · rw [hslot]
        have h := P06TwoTreeMask.maskedClauseLift_degree
          (oldNode k) (cloneNode k) (active k) (sign k) H
          (Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 1)
          hHdegree
        exact (P06GlobalSlots.embedClause_degree k _).trans (by omega)

/-- The executable allocator gives deterministic source data, and the path
constructors turn it into all slot DAGs before one shared substitution of the
caller-provided original certificate DAG. -/
theorem executableCircuitTranslation {n c m : ℕ}
    (kind : Fin m → Fin n ⊕ Fin c) (vars : Fin c → Fin 3 → Fin n)
    (active sign : Fin c → Fin 3 → Bool)
    (certificate : MvPolynomial (Fin n ⊕ Fin m) (ZMod 2))
    (source : F₂Circuit (Fin n ⊕ Fin m))
    (hsource : polynomialValue source = certificate) :
    let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
    let depth := P06ExecutableActiveAllocation.executableDepth vars active
    let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
    let clone := P06ExecutableActiveAllocation.executableClone vars active
    let hrep := fun i => (allocation.2.1 i).2.1
    let hclone := allocation.2.2.1
    let hdepth := fun i => (allocation.2.1 i).1
    let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepth
    polynomialValue (substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source) =
      P06CertificateComposition.translate (fun i => (i, .leaf (rep i)))
        (fun j => polynomialValue (slots j)) certificate ∧
    (substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source).size ≤
      source.size + n + m *
        (96 * P06OccurrenceBound.maxDepth depth + 79) := by
  let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
  let depth := P06ExecutableActiveAllocation.executableDepth vars active
  let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
  let clone := P06ExecutableActiveAllocation.executableClone vars active
  have hrep : ∀ i, (rep i).length = depth i := fun i => (allocation.2.1 i).2.1
  have hclone : ∀ j i, (clone j i).length = depth (vars j i) := allocation.2.2.1
  have hdepth : ∀ i, 0 < depth i := fun i => (allocation.2.1 i).1
  let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepth
  have hK : ∀ i, depth i ≤ P06OccurrenceBound.maxDepth depth := by
    intro i
    exact Finset.le_sup (f := depth) (Finset.mem_univ i)
  have heval := automaticTwoTreeSubstitution_aeval depth rep kind vars clone active sign
    hrep hclone hdepth source
  have hsize := automaticTwoTreeSubstitution_size_bound depth rep kind vars clone active sign
    hrep hclone hdepth (P06OccurrenceBound.maxDepth depth) hK source
  rw [hsource] at heval
  constructor
  · change polynomialValue (substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (rep i)))
        (automaticPathSlotCircuits depth rep kind vars clone active sign
          hrep hclone hdepth)) source) =
      certificateTranslate (fun i => (i, .leaf (rep i)))
        (fun j => polynomialValue (automaticPathSlotCircuits depth rep kind vars clone active sign
          hrep hclone hdepth j)) certificate
    exact heval
  · simpa [slots, executablePathSlots, depth, rep, clone, allocation] using hsize

/-- The deterministic shared path-slot circuit itself is an IPS certificate:
all slot identities are proved for these exact DAGs, then the generic
composition theorem is applied to their polynomial values. -/
theorem executableCircuitTranslation_IPS {n c m : ℕ}
    (kind : Fin m → Fin n ⊕ Fin c) (vars : Fin c → Fin 3 → Fin n)
    (active sign : Fin c → Fin 3 → Bool)
    (certificate : MvPolynomial (Fin n ⊕ Fin m) (ZMod 2))
    (source : F₂Circuit (Fin n ⊕ Fin m))
    (hsource : polynomialValue source = certificate)
    (hzero : MvPolynomial.aeval P06CertificateComposition.zeroValues certificate = 0)
    (hone : MvPolynomial.aeval
      (P06CertificateComposition.generatorValues
        (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign))
      certificate = 1) :
    let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
    let depth := P06ExecutableActiveAllocation.executableDepth vars active
    let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
    let clone := P06ExecutableActiveAllocation.executableClone vars active
    let hrep := fun i => (allocation.2.1 i).2.1
    let hclone := allocation.2.2.1
    let hdepth := fun i => (allocation.2.1 i).1
    let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepth
    let output := substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source
    MvPolynomial.aeval P06CertificateComposition.zeroValues (polynomialValue output) = 0 ∧
    MvPolynomial.aeval
      (P06GlobalSlots.globalValues
        (P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign))
      (polynomialValue output) = 1 ∧
    (polynomialValue output).totalDegree ≤ certificate.totalDegree +
      P06CNFPullback.sourceYDegree certificate *
        (Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 2) ∧
    P06GlobalSlots.Allowed (P06TwoTreeCombined.groupedEdge depth)
      (polynomialValue output) ∧
    P06FiniteSupport.GlobalFiniteNodes depth (polynomialValue output) ∧
    output.size ≤ source.size + n + m *
      (96 * P06OccurrenceBound.maxDepth depth + 79) := by
  let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
  let depth := P06ExecutableActiveAllocation.executableDepth vars active
  let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
  let clone := P06ExecutableActiveAllocation.executableClone vars active
  have hrep : ∀ i, (rep i).length = depth i := fun i => (allocation.2.1 i).2.1
  have hclone : ∀ j i, (clone j i).length = depth (vars j i) := allocation.2.2.1
  have hdepthPos : ∀ i, 0 < depth i := fun i => (allocation.2.1 i).1
  have hdepthBound : ∀ i, depth i ≤ P06OccurrenceBound.maxDepth depth := by
    intro i
    simpa [P06OccurrenceBound.maxDepth] using
      (Finset.le_sup (f := depth) (Finset.mem_univ i))
  have hdepth : ∀ i, 0 < depth i ∧ depth i ≤ P06OccurrenceBound.maxDepth depth :=
    fun i => ⟨hdepthPos i, hdepthBound i⟩
  let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepthPos
  let output := substituteSumFamily
    (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source
  let repr : Fin n → Fin n × Node := fun i => (i, .leaf (rep i))
  let slotPolys := fun j => polynomialValue (slots j)
  let H := Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 3
  have hslotspec := executablePathSlots_slot_spec depth rep kind vars clone active sign
    hrep hclone hdepth
  have hslotzero : ∀ j,
      MvPolynomial.aeval P06CertificateComposition.zeroValues (slotPolys j) = 0 := by
    intro j
    simpa [slotPolys, slots, executablePathSlots] using (hslotspec j).1
  have hslotgen : ∀ j,
      MvPolynomial.aeval
        (P06CertificateComposition.generatorValues
          (P06MaskedFullCertificate.maskedNewGenerator vars clone active sign))
        (slotPolys j) =
      MvPolynomial.rename repr (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j) := by
    intro j
    change MvPolynomial.aeval
        (P06CertificateComposition.generatorValues
          (P06MaskedFullCertificate.maskedNewGenerator vars clone active sign))
        (polynomialValue
          (automaticPathSlotCircuits depth rep kind vars clone active sign
            hrep hclone hdepthPos j)) =
      MvPolynomial.rename (P06MaskedFullCertificate.representative rep)
        (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign j)
    exact (hslotspec j).2.1
  have hslotsAllowed : ∀ j e,
      Sum.inr (Sum.inl e) ∈ (slotPolys j).vars →
        P06TwoTreeCombined.groupedEdge depth e.1 e.2 := by
    intro j e he
    exact (hslotspec j).2.2.1 e he
  have hslotsFinite : ∀ j, P06FiniteSupport.GlobalFiniteNodes depth (slotPolys j) := by
    intro j
    exact (hslotspec j).2.2.2.1
  have hslotsDegree : ∀ j, (slotPolys j).totalDegree ≤ H := by
    intro j
    simpa [slotPolys, slots, executablePathSlots, H] using
      (hslotspec j).2.2.2.2
  have hid := P06CertificateComposition.translate_certificate_with_degree
    repr (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign)
    (P06MaskedFullCertificate.maskedNewGenerator vars clone active sign)
    slotPolys certificate H hzero hone hslotzero hslotgen
    (by dsimp [H]; omega) hslotsDegree
  have hallowed := P06CertificateComposition.translate_uses_allowed_edges
    repr (P06TwoTreeCombined.groupedEdge depth) slotPolys certificate hslotsAllowed
  have hreprNodes : ∀ i, (repr i).2 ∈ nodes (depth (repr i).1) := by
    intro i
    exact P06TwinGraph.valid_node_in_list (depth i) (.leaf (rep i)) (hrep i)
  have hfinite := P06FiniteSupport.translate_finite_nodes
    depth repr slotPolys certificate hreprNodes hslotsFinite
  have htrans := executableCircuitTranslation kind vars active sign certificate source hsource
  constructor
  · rw [htrans.1]
    exact hid.1
  constructor
  · rw [htrans.1]
    exact hid.2.1
  constructor
  · rw [htrans.1]
    have hd := hid.2.2
    dsimp [H] at hd
    omega
  constructor
  · rw [htrans.1]
    exact hallowed
  constructor
  · rw [htrans.1]
    exact hfinite
  · simpa [output, slots, executablePathSlots, depth, rep, clone, allocation] using htrans.2


/-- One end-to-end root for the shared forward circuit translation and the
algebraic reverse projection.  The finite graph bounds come from the same
deterministic occurrence allocator used to build the forward circuit. -/
theorem executableCircuitTranslation_bidirectional_IPS {n c m : ℕ}
    (kind : Fin m → Fin n ⊕ Fin c) (vars : Fin c → Fin 3 → Fin n)
    (active sign : Fin c → Fin 3 → Bool)
    (certificate : MvPolynomial (Fin n ⊕ Fin m) (ZMod 2))
    (source : F₂Circuit (Fin n ⊕ Fin m))
    (hsource : polynomialValue source = certificate)
    (hzero : MvPolynomial.aeval P06CertificateComposition.zeroValues certificate = 0)
    (hone : MvPolynomial.aeval
      (P06CertificateComposition.generatorValues
        (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign))
      certificate = 1) :
    let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
    let depth := P06ExecutableActiveAllocation.executableDepth vars active
    let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
    let clone := P06ExecutableActiveAllocation.executableClone vars active
    let hrep := fun i => (allocation.2.1 i).2.1
    let hclone := allocation.2.2.1
    let hdepth := fun i => (allocation.2.1 i).1
    let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepth
    let output := substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source
    MvPolynomial.aeval P06CertificateComposition.zeroValues (polynomialValue output) = 0 ∧
    MvPolynomial.aeval
      (P06GlobalSlots.globalValues
        (P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign))
      (polynomialValue output) = 1 ∧
    (polynomialValue output).totalDegree ≤ certificate.totalDegree +
      P06CNFPullback.sourceYDegree certificate *
        (Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 2) ∧
    output.size ≤ source.size + n + m *
      (96 * P06OccurrenceBound.maxDepth depth + 79) ∧
    P06GlobalSlots.Allowed (P06TwoTreeCombined.groupedEdge depth)
      (polynomialValue output) ∧
    P06FiniteSupport.GlobalFiniteNodes depth (polynomialValue output) ∧
    (∑ g : Fin n, ((nodes (depth g)).length + 2)) ≤
      6 * (n + P06ActiveAllocation.activeLiteralCount active) ∧
    (∑ g : Fin n, (possibleEdges (depth g)).length) ≤
      18 * (n + P06ActiveAllocation.activeLiteralCount active) ∧
    Function.Injective (fun p : P06ActiveAllocation.ActiveLiteralPosition active =>
      P06ActiveAllocation.activeOccurrenceVertex vars clone p.1) ∧
    (∀ v : P06ActiveAllocation.Var n,
      (incidentSlots (depth v.1) v.2).length +
        (P06ActiveAllocation.activeClauseOccurrences vars clone active v).card ≤ 3) ∧
    MvPolynomial.aeval (P06TwoTreeReverse.oldZero (n := n) (c := c))
      (P06TwoTreeReverse.reverseCertificate (polynomialValue output)) = 0 ∧
    MvPolynomial.aeval (P06MaskedReverse.oldValues vars active sign)
      (P06TwoTreeReverse.reverseCertificate (polynomialValue output)) = 1 ∧
    (P06TwoTreeReverse.reverseCertificate (polynomialValue output)).totalDegree ≤
      (polynomialValue output).totalDegree := by
  let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
  let depth := P06ExecutableActiveAllocation.executableDepth vars active
  let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
  let clone := P06ExecutableActiveAllocation.executableClone vars active
  let hrep : ∀ i, (rep i).length = depth i := fun i => (allocation.2.1 i).2.1
  let hclone : ∀ j i, (clone j i).length = depth (vars j i) := allocation.2.2.1
  let hdepth : ∀ i, 0 < depth i := fun i => (allocation.2.1 i).1
  let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepth
  let output := substituteSumFamily
    (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source
  have hforward := executableCircuitTranslation_IPS
    kind vars active sign certificate source hsource hzero hone
  rcases hforward with ⟨houtZero, houtOne, houtDegree, houtAllowed, houtFinite, houtSize⟩
  have halloc := P06ExecutableActiveAllocation.executable_allocation_spec vars active
  have htree := P06ActiveAllocation.total_active_tree_size_bound vars active depth
    (fun g => (halloc.2.1 g).2.2)
  have hedge := P06ActiveAllocation.total_active_edge_cover_bound vars active depth
    (fun g => (halloc.2.1 g).2.2)
  have hinj : Function.Injective (fun p : P06ActiveAllocation.ActiveLiteralPosition active =>
      P06ActiveAllocation.activeOccurrenceVertex vars clone p.1) := by
    simpa [clone] using halloc.2.2.2
  have hocc : ∀ v : P06ActiveAllocation.Var n,
      (incidentSlots (depth v.1) v.2).length +
        (P06ActiveAllocation.activeClauseOccurrences vars clone active v).card ≤ 3 := by
    intro v
    exact P06ActiveAllocation.three_active_occurrences_per_vertex
      depth vars clone active hinj v
  have hreverse := P06MaskedReverse.masked_reverse_certificate
    depth vars clone active sign (polynomialValue output) houtAllowed houtZero houtOne
  exact ⟨houtZero, houtOne, houtDegree, houtSize, houtAllowed, houtFinite,
    htree, hedge, hinj, hocc, hreverse.1, hreverse.2.1, hreverse.2.2⟩


end
end P06TwoTreeCircuit

end

theorem solution : P06TwoTreeCircuit.BidirectionalIPS := by
  exact @P06TwoTreeCircuit.executableCircuitTranslation_bidirectional_IPS

#print axioms P06TwoTreeCircuit.executableCircuitTranslation_IPS
#print axioms P06MaskedReverse.masked_reverse_certificate
#print axioms P06TwoTreeCircuit.executableCircuitTranslation_bidirectional_IPS
#print axioms solution
