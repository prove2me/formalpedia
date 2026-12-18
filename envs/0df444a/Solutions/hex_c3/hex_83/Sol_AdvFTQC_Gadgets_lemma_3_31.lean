-- Prove2me | solution 1 for AdvFTQC.Gadgets.lemma_3_31
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:22:49.985382+00:00
-- url     : https://prove2.me/submissions/0c0543bd-e941-473c-90ab-0d5ae54060f6

import Mathlib
import Definitions.hex_ad.hex_b8.Def_AdvFTQC_Gadgets_FaultTolerance
import Definitions.hex_54.hex_00.Def_AdvFTQC_Gadgets_Composition

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open scoped BigOperators Matrix

open AdvFTQC.Gadgets

namespace L317

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma exp_mod (a p : ℕ) (hp : p ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have h3 : a % p + p * (a / p) = a := Nat.mod_add_div a p
  have h4 : (((a % p : ℕ) : ℂ)) + (p : ℂ) * ((a / p : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast h3
  have h5 : 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ) +
        ((a / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← h4]
    field_simp
  rw [h5, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma traceChar_add (x y : F) : traceChar F (x + y) = traceChar F x * traceChar F y := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  unfold traceChar
  rw [map_add, ZMod.val_add, exp_mod _ _ (Fact.out : (ringChar F).Prime).ne_zero,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma traceChar_zero : traceChar F 0 = 1 := by
  unfold traceChar
  simp

lemma traceChar_mul_neg (x : F) : traceChar F x * traceChar F (-x) = 1 := by
  rw [← traceChar_add, add_neg_cancel, traceChar_zero]

lemma norm_traceChar (x : F) : ‖traceChar F x‖ = 1 := by
  letI := ZMod.algebra F (ringChar F)
  unfold traceChar
  set v := (Algebra.trace (ZMod (ringChar F)) F x).val
  have heq : 2 * ↑Real.pi * Complex.I * (v : ℂ) / (ringChar F : ℂ) =
      (((2 * Real.pi * v / ringChar F : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma star_traceChar (x : F) : star (traceChar F x) = traceChar F (-x) := by
  have h1 : traceChar F x * star (traceChar F x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_traceChar]
    simp
  have h2 := traceChar_mul_neg x
  have hne : traceChar F x ≠ 0 := by
    intro h
    have := norm_traceChar x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma traceChar_nontrivial (c : F) (hc : c ≠ 0) : ∃ t, traceChar F (c * t) ≠ 1 := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨t, ht⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
  refine ⟨t, ?_⟩
  unfold traceChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  set v := (Algebra.trace (ZMod (ringChar F)) F (c * t)).val with hv
  set p := ringChar F
  have hvpos : 0 < v := by
    rw [hv]
    exact Nat.pos_of_ne_zero (fun h => ht ((ZMod.val_eq_zero _).mp h))
  have hvlt : v < p := ZMod.val_lt _
  have hp : (p : ℂ) ≠ 0 := by
    have := (Fact.out : p.Prime).pos
    exact_mod_cast this.ne'
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : (v : ℂ) = m * p := by
    have h1 : (2 * Real.pi * Complex.I) * ((v : ℂ) / p) = (2 * Real.pi * Complex.I) * m := by
      rw [← mul_div_assoc]
      rw [hm]
      ring
    have h2 := mul_left_cancel₀ hπ h1
    rw [div_eq_iff hp] at h2
    exact h2
  have hm'' : (v : ℤ) = m * p := by exact_mod_cast hm'
  have hm0 : 0 < m := by
    have : (0 : ℤ) < m * p := by rw [← hm'']; exact_mod_cast hvpos
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact pos_of_mul_pos_left this hp0.le
  have : (p : ℤ) ≤ v := by
    rw [hm'']
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    nlinarith
  have : p ≤ v := by exact_mod_cast this
  omega

lemma sum_traceChar (c : F) :
    ∑ t : F, traceChar F (c * t) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [traceChar_zero]
  · obtain ⟨t0, ht0⟩ := traceChar_nontrivial c hc
    set S := ∑ t : F, traceChar F (c * t)
    have h1 : traceChar F (c * t0) * S = S := by
      rw [Finset.mul_sum]
      have : ∀ t, traceChar F (c * t0) * traceChar F (c * t) = traceChar F (c * (t0 + t)) := by
        intro t
        rw [← traceChar_add, mul_add]
      simp only [this]
      exact Equiv.sum_comp (Equiv.addLeft t0) (fun t => traceChar F (c * t))
    have h2 : (traceChar F (c * t0) - 1) * S = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) ht0
    · exact h

lemma traceChar_sum {ι : Type} (s : Finset ι) (f : ι → F) :
    traceChar F (∑ i ∈ s, f i) = ∏ i ∈ s, traceChar F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceChar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, traceChar_add, ih]

lemma sum_traceChar_dot {X : Type} [Fintype X] [DecidableEq X] (c : X → F) :
    ∑ x : X → F, traceChar F (c ⬝ᵥ x) =
      if c = 0 then (Fintype.card F : ℂ) ^ Fintype.card X else 0 := by
  have h1 : ∀ x : X → F, traceChar F (c ⬝ᵥ x) = ∏ v, traceChar F (c v * x v) := by
    intro x
    rw [dotProduct, traceChar_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun v t => traceChar F (c v * t))]
  simp only [sum_traceChar]
  split_ifs with hc
  · subst hc
    simp
  · obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

section Paulis

variable {X : Type} [Fintype X] [DecidableEq X]

lemma pauli_apply (a b y x : X → F) :
    pauli a b y x = if y = x + a then traceChar F (b ⬝ᵥ x) else 0 := rfl

lemma trace_pauli (a b a' b' : X → F) :
    Matrix.trace ((pauli a b)ᴴ * pauli a' b') =
      if (a, b) = (a', b') then (Fintype.card F : ℂ) ^ Fintype.card X else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, pauli_apply]
  have h1 : ∀ x : X → F, (∑ y : X → F, star (if y = x + a then traceChar F (b ⬝ᵥ x) else 0) *
      (if y = x + a' then traceChar F (b' ⬝ᵥ x) else 0)) =
        if a = a' then traceChar F ((b' - b) ⬝ᵥ x) else 0 := by
    intro x
    rw [Finset.sum_eq_single (x + a)]
    · rw [if_pos rfl]
      by_cases haa : a = a'
      · subst haa
        rw [if_pos rfl, if_pos rfl, star_traceChar, ← traceChar_add, sub_dotProduct]
        congr 1
        ring
      · rw [if_neg (fun h => haa (add_left_cancel h)), if_neg haa, mul_zero]
    · intro y _ hy
      rw [if_neg hy, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  by_cases haa : a = a'
  · subst haa
    rw [Finset.sum_congr rfl (fun x _ => if_pos rfl), sum_traceChar_dot]
    by_cases hbb : b = b'
    · subst hbb
      simp
    · rw [if_neg (sub_ne_zero.mpr (Ne.symm hbb)),
        if_neg (fun h => hbb (Prod.mk.inj h).2)]
  · simp only [if_neg haa, Finset.sum_const_zero]
    rw [if_neg (fun h => haa (Prod.mk.inj h).1)]

lemma pauli_linearIndependent :
    LinearIndependent ℂ (fun P : (X → F) × (X → F) => pauli P.1 P.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg Q
  have h := congrArg (fun M => Matrix.trace ((pauli Q.1 Q.2)ᴴ * M)) hg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, trace_pauli,
    Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at h
  rw [Finset.sum_eq_single Q] at h
  · rw [if_pos rfl] at h
    have hq : ((Fintype.card F : ℂ) ^ Fintype.card X) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h).resolve_right hq
  · intro P _ hP
    rw [if_neg (fun h => hP (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Pauli basis of the operator space. -/
noncomputable def bOp : Module.Basis ((X → F) × (X → F)) ℂ (Op F X) :=
  basisOfLinearIndependentOfCardEqFinrank pauli_linearIndependent (by
    rw [Module.finrank_matrix, Fintype.card_prod, Module.finrank_self, mul_one])

lemma bOp_apply (P : (X → F) × (X → F)) : (bOp P : Op F X) = pauli P.1 P.2 := by
  simp [bOp]

lemma pauliSup_apply (a b a' b' : X → F) (ρ : Op F X) :
    pauliSup a b a' b' ρ = pauli a b * (ρ * pauli a' b') := rfl

lemma mul_single_mul (A B : Op F X) (x y z w : X → F) :
    (A * (Matrix.single x y (1 : ℂ) * B)) z w = A z x * B y w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [Matrix.single_apply]
    · intro c _ hc
      simp [Matrix.single_apply, Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro d _
    simp [Matrix.single_apply, Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauliSup_linearIndependent :
    LinearIndependent ℂ (fun P : ((X → F) × (X → F)) × ((X → F) × (X → F)) =>
      pauliSup P.1.1 P.1.2 P.2.1 P.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg PP
  have key : ∀ x y z w : X → F, ∑ P : ((X → F) × (X → F)) × ((X → F) × (X → F)),
      g P * (pauli P.1.1 P.1.2 z x * pauli P.2.1 P.2.2 y w) = 0 := by
    intro x y z w
    have := congrArg (fun O : SupOp F X X => O (Matrix.single x y 1) z w) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pauliSup_apply,
      Matrix.sum_apply, Matrix.smul_apply, LinearMap.zero_apply, Matrix.zero_apply,
      smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [mul_single_mul]
  have step1 : ∀ z x : X → F, ∀ P' : (X → F) × (X → F),
      ∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x = 0 := by
    intro z x
    have hmat : ∑ P' : (X → F) × (X → F),
        (∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x) • pauli P'.1 P'.2 = 0 := by
      ext y w
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      calc ∑ P' : (X → F) × (X → F), (∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x) *
            pauli P'.1 P'.2 y w
          = ∑ P' : (X → F) × (X → F), ∑ P : (X → F) × (X → F),
              g (P, P') * (pauli P.1 P.2 z x * pauli P'.1 P'.2 y w) := by
            refine Finset.sum_congr rfl (fun P' _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun P _ => ?_)
            ring
        _ = ∑ P : (X → F) × (X → F), ∑ P' : (X → F) × (X → F),
              g (P, P') * (pauli P.1 P.2 z x * pauli P'.1 P'.2 y w) := Finset.sum_comm
        _ = 0 := by
            have key2 := key x y z w
            rw [Fintype.sum_prod_type] at key2
            exact key2
    exact Fintype.linearIndependent_iff.mp pauli_linearIndependent _ hmat
  have step2 : ∀ P' : (X → F) × (X → F), ∑ P : (X → F) × (X → F), g (P, P') • pauli P.1 P.2 = 0 := by
    intro P'
    ext z x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact step1 z x P'
  exact Fintype.linearIndependent_iff.mp pauli_linearIndependent _ (step2 PP.2) PP.1

/-- The Pauli basis of the superoperator space. -/
noncomputable def bSup :
    Module.Basis (((X → F) × (X → F)) × ((X → F) × (X → F))) ℂ (SupOp F X X) :=
  basisOfLinearIndependentOfCardEqFinrank pauliSup_linearIndependent (by
    have h1 : Module.finrank ℂ (Op F X) = Fintype.card (X → F) * Fintype.card (X → F) := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    rw [Module.finrank_linearMap ℂ ℂ (Op F X) (Op F X), h1, Fintype.card_prod, Fintype.card_prod])

lemma bSup_apply (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) :
    (bSup P : SupOp F X X) = pauliSup P.1.1 P.1.2 P.2.1 P.2.2 := by
  simp [bSup]

end Paulis

open Classical in
lemma supp_formula {V ι Y : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y]
    (b : Module.Basis ι ℂ V) (σ : ι → Finset Y) (SuppIn : V → Finset Y → Prop)
    (hS : ∀ v S, SuppIn v S ↔ v ∈ Submodule.span ℂ (b '' {P | σ P ⊆ S}))
    (v : V) (α : ι → ℂ) (hv : v = ∑ P, α P • b P) :
    (Finset.univ.filter fun y => ∀ S, SuppIn v S → y ∈ S) =
      (Finset.univ.filter fun P => α P ≠ 0).biUnion σ := by
  have hrepr : ∀ P, b.repr v P = α P := by
    intro P
    rw [hv, map_sum]
    simp [Finsupp.single_apply]
  have key : ∀ S, SuppIn v S ↔ (Finset.univ.filter fun P => α P ≠ 0).biUnion σ ⊆ S := by
    intro S
    rw [hS, Module.Basis.mem_span_image]
    constructor
    · intro h y hy
      rw [Finset.mem_biUnion] at hy
      obtain ⟨P, hP, hyP⟩ := hy
      have hmem : P ∈ (b.repr v).support := by
        rw [Finsupp.mem_support_iff, hrepr]
        simpa using hP
      exact (h hmem) hyP
    · intro h P hP
      have hα : α P ≠ 0 := by
        rw [← hrepr]
        exact Finsupp.mem_support_iff.mp hP
      intro y hy
      exact h (Finset.mem_biUnion.mpr ⟨P, by simpa using hα, hy⟩)
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h _ ((key _).mpr (subset_refl _))
  · intro hy S hS'
    exact (key S).mp hS' hy

section Support

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The support of a Pauli `X^a Z^b`. -/
def σOp (P : (X → F) × (X → F)) : Finset X := Finset.univ.filter fun x => P.1 x ≠ 0 ∨ P.2 x ≠ 0

/-- Restriction to `S`. -/
def res (S : Finset X) (a : X → F) : ↥S → F := fun s => a s

/-- Extension by zero from `S`. -/
def ext0 (S : Finset X) (a : ↥S → F) : X → F := fun x => if h : x ∈ S then a ⟨x, h⟩ else 0

lemma res_ext0 (S : Finset X) (a : ↥S → F) : res S (ext0 S a) = a := by
  funext s
  simp [res, ext0, s.2]

lemma ext0_out (S : Finset X) (a : ↥S → F) (x : X) (hx : x ∉ S) : ext0 S a x = 0 := by
  simp [ext0, hx]

lemma σOp_ext0 (S : Finset X) (a b : ↥S → F) : σOp (ext0 S a, ext0 S b) ⊆ S := by
  intro x hx
  simp only [σOp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  by_contra hxS
  rw [ext0_out S a x hxS, ext0_out S b x hxS] at hx
  simp at hx

lemma dot_res (S : Finset X) (b y : X → F) (hb : ∀ x, x ∉ S → b x = 0) :
    b ⬝ᵥ y = res S b ⬝ᵥ res S y := by
  unfold dotProduct res
  rw [Finset.sum_coe_sort S (fun x => b x * y x)]
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro x _ hx
  rw [hb x hx, zero_mul]

lemma pauli_split (S : Finset X) (a b : X → F) (hab : σOp (a, b) ⊆ S) :
    pauli a b = splitOp S (pauli (res S a) (res S b)) 1 := by
  have ha : ∀ x, x ∉ S → a x = 0 := by
    intro x hx
    by_contra h
    exact hx (hab (by simp [σOp, h]))
  have hb : ∀ x, x ∉ S → b x = 0 := by
    intro x hx
    by_contra h
    exact hx (hab (by simp [σOp, h]))
  ext y y'
  simp only [pauli_apply, splitOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y' + a
  · have h1 : (fun s : ↥S => y s) = (fun s : ↥S => y' s) + res S a := by
      funext s
      simp [h, res]
    have h2 : (fun s : {x // x ∉ S} => y s) = fun s : {x // x ∉ S} => y' s := by
      funext s
      rw [h]
      simp [ha s s.2]
    rw [if_pos h, dot_res S b y' hb]
    rw [if_pos h1, if_pos h2, mul_one]
    rfl
  · rw [if_neg h]
    by_cases h1 : (fun s : ↥S => y s) = (fun s : ↥S => y' s) + res S a
    · have h2 : ¬ (fun s : {x // x ∉ S} => y s) = fun s : {x // x ∉ S} => y' s := by
        intro h2
        apply h
        funext x
        by_cases hx : x ∈ S
        · have := congrFun h1 ⟨x, hx⟩
          simpa [res] using this
        · have := congrFun h2 ⟨x, hx⟩
          simp only at this
          simp [this, ha x hx]
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- `A ↦ A ⊗ I` on the qudits outside `S`. -/
noncomputable def splitL (S : Finset X) : Op F ↥S →ₗ[ℂ] Op F X where
  toFun A := splitOp S A 1
  map_add' A A' := by
    ext y y'
    simp [splitOp, add_mul]
  map_smul' c A := by
    ext y y'
    simp [splitOp, mul_assoc]

lemma opSuppIn_iff (S : Finset X) (v : Op F X) :
    OpSuppIn v S ↔ v ∈ Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F X)) '' {P | σOp P ⊆ S}) := by
  constructor
  · rintro ⟨AS, rfl⟩
    rw [← (bOp : Module.Basis _ ℂ (Op F ↥S)).sum_repr AS]
    have : splitOp S (∑ Q, ((bOp : Module.Basis _ ℂ (Op F ↥S)).repr AS Q) •
        (bOp : Module.Basis _ ℂ (Op F ↥S)) Q) 1 =
        splitL S (∑ Q, ((bOp : Module.Basis _ ℂ (Op F ↥S)).repr AS Q) •
          (bOp : Module.Basis _ ℂ (Op F ↥S)) Q) := rfl
    rw [this, map_sum]
    apply Submodule.sum_mem
    intro Q _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(ext0 S Q.1, ext0 S Q.2), σOp_ext0 S Q.1 Q.2, ?_⟩
    rw [bOp_apply, bOp_apply, pauli_split S _ _ (σOp_ext0 S Q.1 Q.2), res_ext0, res_ext0]
    rfl
  · intro hv
    have hle : Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F X)) '' {P | σOp P ⊆ S}) ≤
        LinearMap.range (splitL (F := F) S) := by
      rw [Submodule.span_le]
      rintro w ⟨P, hP, rfl⟩
      rw [bOp_apply, pauli_split S P.1 P.2 hP]
      exact ⟨_, rfl⟩
    obtain ⟨AS, hAS⟩ := hle hv
    exact ⟨AS, hAS.symm⟩

lemma splitOp_mul (S : Finset X) (A A' : Op F ↥S) (B B' : Op F {x // x ∉ S}) :
    splitOp S A B * splitOp S A' B' = splitOp S (A * A') (B * B') := by
  ext y y''
  simp only [Matrix.mul_apply, splitOp, Matrix.of_apply]
  rw [Finset.sum_mul_sum]
  rw [← (Equiv.piEquivPiSubtypeProd (fun x : X => x ∈ S) (fun _ => F)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun zS _ => Finset.sum_congr rfl (fun zSc _ => ?_))
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
  have e1 : (fun s : ↥S => (fun x : X => if h : x ∈ S then zS ⟨x, h⟩ else zSc ⟨x, h⟩) (s : X)) = zS := by
    funext s
    simp [s.2]
  have e2 : (fun s : {x // x ∉ S} =>
      (fun x : X => if h : x ∈ S then zS ⟨x, h⟩ else zSc ⟨x, h⟩) (s : X)) = zSc := by
    funext s
    simp [s.2]
  simp only [e1, e2]
  ring

/-- `A ↦ A ⊗ B` for a fixed `B`. -/
noncomputable def splitLB (S : Finset X) (B : Op F {x // x ∉ S}) : Op F ↥S →ₗ[ℂ] Op F X where
  toFun A := splitOp S A B
  map_add' A A' := by
    ext y y'
    simp [splitOp, add_mul]
  map_smul' c A := by
    ext y y'
    simp [splitOp, mul_assoc]

/-- The support of a Pauli superoperator. -/
def σSup (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) : Finset X := σOp P.1 ∪ σOp P.2

lemma pauliSup_split (S : Finset X) (P : ((X → F) × (X → F)) × ((X → F) × (X → F)))
    (hP : σSup P ⊆ S) (A : Op F ↥S) (B : Op F {x // x ∉ S}) :
    pauliSup P.1.1 P.1.2 P.2.1 P.2.2 (splitOp S A B) =
      splitOp S (pauliSup (res S P.1.1) (res S P.1.2) (res S P.2.1) (res S P.2.2) A) B := by
  have h1 : σOp P.1 ⊆ S := fun x hx => hP (Finset.mem_union_left _ hx)
  have h2 : σOp P.2 ⊆ S := fun x hx => hP (Finset.mem_union_right _ hx)
  rw [pauliSup_apply, pauliSup_apply, pauli_split S P.1.1 P.1.2 h1, pauli_split S P.2.1 P.2.2 h2,
    splitOp_mul, splitOp_mul, Matrix.mul_one, Matrix.one_mul]

lemma span_splitOp (S : Finset X) :
    Submodule.span ℂ {M : Op F X | ∃ A B, M = splitOp S A B} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.sum_mem
  intro y' _
  have hsingle : Matrix.single y y' (M y y') = M y y' • (Matrix.single y y' (1 : ℂ)) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsingle]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨Matrix.single (fun s : ↥S => y s) (fun s : ↥S => y' s) 1,
    Matrix.single (fun s : {x // x ∉ S} => y s) (fun s : {x // x ∉ S} => y' s) 1, ?_⟩
  ext z z'
  simp only [splitOp, Matrix.of_apply, Matrix.single_apply]
  by_cases hz : y = z ∧ y' = z'
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  · rw [if_neg hz]
    symm
    by_cases hS : ((fun s : ↥S => y s) = (fun s : ↥S => z s) ∧
        (fun s : ↥S => y' s) = (fun s : ↥S => z' s))
    · have hSc : ¬ ((fun s : {x // x ∉ S} => y s) = (fun s : {x // x ∉ S} => z s) ∧
          (fun s : {x // x ∉ S} => y' s) = (fun s : {x // x ∉ S} => z' s)) := by
        rintro ⟨h3, h4⟩
        apply hz
        constructor
        · funext x
          by_cases hx : x ∈ S
          · exact congrFun hS.1 ⟨x, hx⟩
          · exact congrFun h3 ⟨x, hx⟩
        · funext x
          by_cases hx : x ∈ S
          · exact congrFun hS.2 ⟨x, hx⟩
          · exact congrFun h4 ⟨x, hx⟩
      rw [if_neg hSc, mul_zero]
    · rw [if_neg hS, zero_mul]

/-- The superoperators supported in `S`. -/
def supInSub (S : Finset X) : Submodule ℂ (SupOp F X X) where
  carrier := {O | SupSuppIn O S}
  zero_mem' := ⟨0, fun A B => by
    show (0 : SupOp F X X) (splitOp S A B) = splitOp S ((0 : SupOp F ↥S ↥S) A) B
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    exact ((splitLB S B).map_zero).symm⟩
  add_mem' := by
    rintro O₁ O₂ ⟨OS₁, h₁⟩ ⟨OS₂, h₂⟩
    refine ⟨OS₁ + OS₂, fun A B => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    exact ((splitLB S B).map_add (OS₁ A) (OS₂ A)).symm
  smul_mem' := by
    rintro c O ⟨OS, h⟩
    refine ⟨c • OS, fun A B => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
    exact ((splitLB S B).map_smul c (OS A)).symm

lemma supSuppIn_iff (S : Finset X) (O : SupOp F X X) :
    SupSuppIn O S ↔
      O ∈ Submodule.span ℂ ((bSup : Module.Basis _ ℂ (SupOp F X X)) '' {P | σSup P ⊆ S}) := by
  constructor
  · rintro ⟨OS, hOS⟩
    set c := (bSup : Module.Basis _ ℂ (SupOp F ↥S ↥S)).repr OS with hc
    set O' : SupOp F X X := ∑ Q, c Q • pauliSup (ext0 S Q.1.1) (ext0 S Q.1.2)
      (ext0 S Q.2.1) (ext0 S Q.2.2) with hO'
    have hσ : ∀ Q : ((↥S → F) × (↥S → F)) × ((↥S → F) × (↥S → F)),
        σSup ((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2)) ⊆ S := by
      intro Q
      exact Finset.union_subset (σOp_ext0 S _ _) (σOp_ext0 S _ _)
    have hOO' : O = O' := by
      apply LinearMap.ext_on (span_splitOp S)
      rintro M ⟨A, B, rfl⟩
      rw [hOS, hO', LinearMap.sum_apply]
      have : ∀ Q : ((↥S → F) × (↥S → F)) × ((↥S → F) × (↥S → F)),
          (c Q • pauliSup (ext0 S Q.1.1) (ext0 S Q.1.2) (ext0 S Q.2.1) (ext0 S Q.2.2))
            (splitOp S A B) = splitLB S B (c Q • pauliSup Q.1.1 Q.1.2 Q.2.1 Q.2.2 A) := by
        intro Q
        rw [LinearMap.smul_apply, map_smul]
        congr 1
        have := pauliSup_split S ((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2))
          (hσ Q) A B
        simp only [res_ext0] at this
        exact this
      simp only [this]
      rw [← map_sum]
      show splitOp S (OS A) B = splitOp S _ B
      congr 1
      conv_lhs => rw [← (bSup : Module.Basis _ ℂ (SupOp F ↥S ↥S)).sum_repr OS]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      simp only [LinearMap.smul_apply, bSup_apply, hc]
    rw [hOO', hO']
    apply Submodule.sum_mem
    intro Q _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2)), hσ Q, ?_⟩
    rw [bSup_apply]
  · intro hO
    have hle : Submodule.span ℂ ((bSup : Module.Basis _ ℂ (SupOp F X X)) '' {P | σSup P ⊆ S}) ≤
        supInSub S := by
      rw [Submodule.span_le]
      rintro O ⟨P, hP, rfl⟩
      refine ⟨pauliSup (res S P.1.1) (res S P.1.2) (res S P.2.1) (res S P.2.2), fun A B => ?_⟩
      rw [bSup_apply]
      exact pauliSup_split S P hP A B
    exact hle hO

end Support

end L317

namespace G330

open L317

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Basic

lemma supSupp_pauliSup {X : Type} [Fintype X] [DecidableEq X]
    (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) :
    supSupp (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) = σSup P := by
  classical
  have h := supp_formula (bSup : Module.Basis _ ℂ (SupOp F X X)) σSup (fun v S => SupSuppIn v S)
    (fun v S => supSuppIn_iff S v) (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) (Pi.single P 1) (by
      rw [Finset.sum_eq_single P]
      · simp [bSup_apply]
      · intro Q _ hQ
        simp [Pi.single_apply, hQ]
      · intro h
        exact absurd (Finset.mem_univ _) h)
  unfold supSupp
  rw [h]
  ext x
  simp [Finset.mem_biUnion, Pi.single_apply]

/-- Every superoperator is a combination of Pauli superoperators supported in its support. -/
lemma supSupp_decomp {X : Type} [Fintype X] [DecidableEq X] (O : SupOp F X X) :
    ∀ P, (bSup : Module.Basis _ ℂ (SupOp F X X)).repr O P ≠ 0 → σSup P ⊆ supSupp O := by
  classical
  intro P hP
  have h := supp_formula (bSup : Module.Basis _ ℂ (SupOp F X X)) σSup (fun v S => SupSuppIn v S)
    (fun v S => supSuppIn_iff S v) O ((bSup : Module.Basis _ ℂ (SupOp F X X)).repr O)
    ((bSup : Module.Basis _ ℂ (SupOp F X X)).sum_repr O).symm
  unfold supSupp
  rw [h]
  intro x hx
  rw [Finset.mem_biUnion]
  exact ⟨P, by simp [hP], hx⟩

lemma sum_sumArrow {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Type} [AddCommMonoid M] (f : ((X ⊕ Y) → F) → M) :
    ∑ z, f z = ∑ z1 : X → F, ∑ z2 : Y → F, f (Sum.elim z1 z2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X Y F) _ _
    (fun z => by simp [Equiv.sumArrowEquivProdArrow])).trans rfl

lemma liouville_ofLiouville {X Y : Type} [Fintype X] [DecidableEq X]
    (L : Matrix ((Y → F) × (Y → F)) ((X → F) × (X → F)) ℂ) : liouville (ofLiouville L) = L := by
  ext yy xx
  simp only [liouville, ofLiouville, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single xx.1]
  · rw [Finset.sum_eq_single xx.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sup_apply_eq {X Y : Type} [Fintype X] [DecidableEq X] (O : SupOp F X Y) (Z : Op F X)
    (y y' : Y → F) : O Z y y' = ∑ w, ∑ w', liouville O (y, y') (w, w') * Z w w' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  rw [map_sum]
  simp only [Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
  rw [show Matrix.single w w' (Z w w') = (Z w w') • Matrix.single w w' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma liouville_supSum {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] (G : SupOp F X₁ Y₁) (H : SupOp F X₂ Y₂) (yy xx) :
    liouville (supSum G H) yy xx =
      liouville G (yy.1 ∘ Sum.inl, yy.2 ∘ Sum.inl) (xx.1 ∘ Sum.inl, xx.2 ∘ Sum.inl) *
        liouville H (yy.1 ∘ Sum.inr, yy.2 ∘ Sum.inr) (xx.1 ∘ Sum.inr, xx.2 ∘ Sum.inr) := by
  have := liouville_ofLiouville (F := F) (X := X₁ ⊕ X₂) (Y := Y₁ ⊕ Y₂) (fun yy xx =>
    liouville G (yy.1 ∘ Sum.inl, yy.2 ∘ Sum.inl) (xx.1 ∘ Sum.inl, xx.2 ∘ Sum.inl) *
      liouville H (yy.1 ∘ Sum.inr, yy.2 ∘ Sum.inr) (xx.1 ∘ Sum.inr, xx.2 ∘ Sum.inr))
  exact congrFun (congrFun this yy) xx

end Basic

section Prod

variable {N A L : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype L] [DecidableEq L]

def nl (y : ((N ⊕ A) ⊕ L) → F) : (N ⊕ L) → F := Sum.elim (y ∘ Sum.inl ∘ Sum.inl) (y ∘ Sum.inr)
def aa (y : ((N ⊕ A) ⊕ L) → F) : A → F := y ∘ Sum.inl ∘ Sum.inr

def prodOp (X : Op F (N ⊕ L)) (Y : Op F A) : Op F ((N ⊕ A) ⊕ L) :=
  Matrix.of fun y y' => X (nl y) (nl y') * Y (aa y) (aa y')

def raE : (((N ⊕ A) ⊕ L) → F) ≃ (((N ⊕ L) → F) × (A → F)) where
  toFun x := (nl x, aa x)
  invFun p := Sum.elim (Sum.elim (p.1 ∘ Sum.inl) p.2) (p.1 ∘ Sum.inr)
  left_inv x := by
    funext z
    rcases z with (n | a) | l <;> rfl
  right_inv p := by
    obtain ⟨u, a⟩ := p
    ext z
    · cases z <;> rfl
    · rfl

lemma sum_ra {M : Type} [AddCommMonoid M] (h : ((N ⊕ L) → F) → (A → F) → M) :
    ∑ x : ((N ⊕ A) ⊕ L) → F, h (nl x) (aa x) = ∑ u, ∑ a, h u a := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (raE (F := F) (N := N) (A := A) (L := L)) _ _ (fun x => rfl)

lemma liouville_id' (zz ww : (L → F) × (L → F)) :
    liouville (LinearMap.id : SupOp F L L) zz ww = if ww.1 = zz.1 ∧ ww.2 = zz.2 then 1 else 0 := by
  show (Matrix.single ww.1 ww.2 (1 : ℂ)) zz.1 zz.2 = _
  rw [Matrix.single_apply]

lemma tensorId_apply' {X : Type} [Fintype X] [DecidableEq X] (G : SupOp F X X) (Z : Op F (X ⊕ L))
    (y y' : (X ⊕ L) → F) :
    tensorId G L Z y y' = ∑ x, ∑ x', liouville G (y ∘ Sum.inl, y' ∘ Sum.inl)
      (x ∘ Sum.inl, x' ∘ Sum.inl) *
        (if x ∘ Sum.inr = y ∘ Sum.inr ∧ x' ∘ Sum.inr = y' ∘ Sum.inr then 1 else 0) * Z x x' := by
  show (∑ x, ∑ x', liouville G (y ∘ Sum.inl, y' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
      liouville (LinearMap.id : SupOp F L L) (y ∘ Sum.inr, y' ∘ Sum.inr)
        (x ∘ Sum.inr, x' ∘ Sum.inr) * Z x x') = _
  simp only [liouville_id']

lemma sum_ra2 {M : Type} [AddCommMonoid M]
    (f : ((N ⊕ L) → F) → (A → F) → ((N ⊕ L) → F) → (A → F) → M) :
    ∑ x : ((N ⊕ A) ⊕ L) → F, ∑ x' : ((N ⊕ A) ⊕ L) → F, f (nl x) (aa x) (nl x') (aa x') =
      ∑ u, ∑ a, ∑ u', ∑ a', f u a u' a' := by
  have h1 : ∀ u a, ∑ x' : ((N ⊕ A) ⊕ L) → F, f u a (nl x') (aa x') = ∑ u', ∑ a', f u a u' a' :=
    fun u a => sum_ra (f u a)
  calc ∑ x : ((N ⊕ A) ⊕ L) → F, ∑ x' : ((N ⊕ A) ⊕ L) → F, f (nl x) (aa x) (nl x') (aa x')
      = ∑ x : ((N ⊕ A) ⊕ L) → F, ∑ u', ∑ a', f (nl x) (aa x) u' a' := by simp only [h1]
    _ = _ := sum_ra (fun u a => ∑ u', ∑ a', f u a u' a')

lemma prod_step (G : SupOp F N N) (H : SupOp F A A) (X : Op F (N ⊕ L)) (Y : Op F A) :
    tensorId (supSum G H) L (prodOp X Y) = prodOp (tensorId G L X) (H Y) := by
  ext y y'
  rw [tensorId_apply']
  simp only [liouville_supSum]
  set Φ : ((N ⊕ L) → F) → ((N ⊕ L) → F) → ℂ := fun u u' =>
    liouville G ((nl y) ∘ Sum.inl, (nl y') ∘ Sum.inl) (u ∘ Sum.inl, u' ∘ Sum.inl) *
      (if u ∘ Sum.inr = (nl y) ∘ Sum.inr ∧ u' ∘ Sum.inr = (nl y') ∘ Sum.inr then 1 else 0) *
        X u u' with hΦ
  set Ψ : (A → F) → (A → F) → ℂ := fun a a' => liouville H (aa y, aa y') (a, a') * Y a a'
    with hΨ
  have hfac : ∀ x x' : ((N ⊕ A) ⊕ L) → F,
      liouville G ((y ∘ Sum.inl) ∘ Sum.inl, (y' ∘ Sum.inl) ∘ Sum.inl)
          ((x ∘ Sum.inl) ∘ Sum.inl, (x' ∘ Sum.inl) ∘ Sum.inl) *
        liouville H ((y ∘ Sum.inl) ∘ Sum.inr, (y' ∘ Sum.inl) ∘ Sum.inr)
          ((x ∘ Sum.inl) ∘ Sum.inr, (x' ∘ Sum.inl) ∘ Sum.inr) *
        (if x ∘ Sum.inr = y ∘ Sum.inr ∧ x' ∘ Sum.inr = y' ∘ Sum.inr then 1 else 0) *
        prodOp X Y x x' = Φ (nl x) (nl x') * Ψ (aa x) (aa x') := by
    intro x x'
    simp only [hΦ, hΨ, prodOp, Matrix.of_apply]
    rw [show (nl x) ∘ Sum.inr = x ∘ Sum.inr from rfl, show (nl y) ∘ Sum.inr = y ∘ Sum.inr from rfl,
      show (nl x') ∘ Sum.inr = x' ∘ Sum.inr from rfl,
      show (nl y') ∘ Sum.inr = y' ∘ Sum.inr from rfl]
    have e1 : ∀ z : ((N ⊕ A) ⊕ L) → F, (nl z) ∘ Sum.inl = (z ∘ Sum.inl) ∘ Sum.inl := fun z => rfl
    have e2 : ∀ z : ((N ⊕ A) ⊕ L) → F, aa z = (z ∘ Sum.inl) ∘ Sum.inr := fun z => rfl
    simp only [e1, e2]
    ring
  simp only [hfac]
  have h2 := sum_ra2 (M := ℂ) (N := N) (A := A) (L := L) (fun u a u' a' => Φ u u' * Ψ a a')
  try simp only [] at h2
  rw [h2]
  have hR : prodOp (tensorId G L X) (H Y) y y' =
      (∑ u, ∑ u', Φ u u') * (∑ a, ∑ a', Ψ a a') := by
    simp only [prodOp, Matrix.of_apply]
    rw [tensorId_apply', sup_apply_eq H Y (aa y) (aa y')]
  rw [hR, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Finset.sum_mul_sum]

end Prod

section Prod2

variable {N A L : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype L] [DecidableEq L]

def zeroA : Op F A := Matrix.of fun y y' => if y = 0 ∧ y' = 0 then 1 else 0

lemma comp_e' {J : Type} (e : J ↪ N) (y : ((N ⊕ A) ⊕ L) → F) :
    y ∘ ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) =
      (nl y) ∘ (e.sumMap (Function.Embedding.refl L)) := by
  funext z
  cases z <;> rfl

lemma range_e'_iff {J : Type} (e : J ↪ N) (v : (N ⊕ A) ⊕ L) :
    v ∈ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) ↔
      match v with
      | Sum.inl (Sum.inl n) => n ∈ Set.range e
      | Sum.inl (Sum.inr _) => False
      | Sum.inr _ => True := by
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | inl j => exact ⟨j, rfl⟩
    | inr l => trivial
  · intro h
    rcases v with (n | a) | l
    · obtain ⟨j, rfl⟩ := h
      exact ⟨Sum.inl j, rfl⟩
    · exact h.elim
    · exact ⟨Sum.inr l, rfl⟩

lemma range_e''_iff {J : Type} (e : J ↪ N) (w : N ⊕ L) :
    w ∈ Set.range (e.sumMap (Function.Embedding.refl L)) ↔
      match w with
      | Sum.inl n => n ∈ Set.range e
      | Sum.inr _ => True := by
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | inl j => exact ⟨j, rfl⟩
    | inr l => trivial
  · intro h
    rcases w with n | l
    · obtain ⟨j, rfl⟩ := h
      exact ⟨Sum.inl j, rfl⟩
    · exact ⟨Sum.inr l, rfl⟩

/-- Conditions off the range of `e'` split into conditions off the range of `e''` and on `A`. -/
lemma off_range_iff {J : Type} (e : J ↪ N) (P : F → F → Prop) (y y' : ((N ⊕ A) ⊕ L) → F) :
    (∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
      P (y v) (y' v)) ↔
    (∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → P (nl y w) (nl y' w)) ∧
      (∀ a, P (aa y a) (aa y' a)) := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun a => ?_⟩
    · rcases w with n | l
      · apply h (Sum.inl (Sum.inl n))
        rw [range_e'_iff]
        rw [range_e''_iff] at hw
        exact hw
      · exact absurd ((range_e''_iff e (Sum.inr l)).mpr trivial) hw
    · apply h (Sum.inl (Sum.inr a))
      rw [range_e'_iff]
      exact id
  · rintro ⟨h1, h2⟩ v hv
    rcases v with (n | a) | l
    · apply h1 (Sum.inl n)
      rw [range_e''_iff]
      rw [range_e'_iff] at hv
      exact hv
    · exact h2 a
    · exact absurd ((range_e'_iff e (Sum.inr l)).mpr trivial) hv

lemma prod_embed {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ N) (σ : Op F (J ⊕ L)) :
    embedZero ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) σ =
      prodOp (embedZero (e.sumMap (Function.Embedding.refl L)) σ) (zeroA (A := A)) := by
  classical
  ext y y'
  simp only [embedZero, prodOp, zeroA, Matrix.of_apply, comp_e']
  have hc := off_range_iff (L := L) (A := A) e (fun p q => p = 0 ∧ q = 0) y y'
  try simp only at hc
  have hA : (∀ a, aa y a = 0 ∧ aa y' a = 0) ↔ (aa y = 0 ∧ aa y' = 0) := by
    constructor
    · intro h
      exact ⟨funext fun a => (h a).1, funext fun a => (h a).2⟩
    · rintro ⟨h1, h2⟩ a
      exact ⟨congrFun h1 a, congrFun h2 a⟩
  by_cases h1 : ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) →
      nl y w = 0 ∧ nl y' w = 0
  · by_cases h2 : aa y = 0 ∧ aa y' = 0
    · rw [if_pos (hc.mpr ⟨h1, hA.mpr h2⟩), if_pos h1, if_pos h2]
      ring
    · rw [if_neg (fun h => h2 (hA.mp (hc.mp h).2)), if_neg h2]
      ring
  · rw [if_neg (fun h => h1 (hc.mp h).1), if_neg h1]
    ring

set_option maxHeartbeats 1000000 in
lemma prod_ptrace {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ N) (X : Op F (N ⊕ L))
    (Y : Op F A) :
    ptraceTo ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) (prodOp X Y) =
      Matrix.trace Y • ptraceTo (e.sumMap (Function.Embedding.refl L)) X := by
  classical
  ext b b'
  simp only [ptraceTo, prodOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, comp_e']
  have hc : ∀ y y' : ((N ⊕ A) ⊕ L) → F, (∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap
      (Function.Embedding.refl L)) → y v = y' v) ↔
      (∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nl y w = nl y' w) ∧
        aa y = aa y' := by
    intro y y'
    rw [off_range_iff (L := L) (A := A) e (fun p q => p = q) y y']
    exact ⟨fun h => ⟨h.1, funext h.2⟩, fun h => ⟨h.1, fun a => congrFun h.2 a⟩⟩
  have hsum := sum_ra2 (M := ℂ) (N := N) (A := A) (L := L) (fun u a u' a' =>
    if (u ∘ e.sumMap (Function.Embedding.refl L) = b ∧ u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
      ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w) ∧ a = a'
    then X u u' * Y a a' else 0)
  have hpt : ∀ y y' : ((N ⊕ A) ⊕ L) → F,
      (if (nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
          y v = y' v then X (nl y) (nl y') * Y (aa y) (aa y') else 0) =
      (if ((nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nl y w = nl y' w) ∧ aa y = aa y'
      then X (nl y) (nl y') * Y (aa y) (aa y') else 0) := by
    intro y y'
    have hiff : ((nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
          y v = y' v) ↔ (((nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nl y w = nl y' w) ∧
          aa y = aa y') := by
      rw [hc y y']
      tauto
    by_cases h : (nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
          y v = y' v
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp only [hpt]
  rw [hsum]
  have hcol : ∀ (u : (N ⊕ L) → F) (a : A → F) (u' : (N ⊕ L) → F),
      ∑ a' : A → F, (if (u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w) ∧ a = a'
        then X u u' * Y a a' else 0) =
      (if u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
        then X u u' else 0) * Y a a := by
    intro u a u'
    rw [Finset.sum_eq_single a]
    · by_cases hC : u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
          u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
          ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
      · rw [if_pos ⟨hC, rfl⟩, if_pos hC]
      · rw [if_neg (fun h => hC h.1), if_neg hC, zero_mul]
    · intro a' _ ha'
      rw [if_neg (fun h => ha' h.2.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hcol]
  rw [Matrix.trace, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u' _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Matrix.diag_apply]
  by_cases hC : u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
      u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
      ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
  · rw [if_pos hC, if_pos hC]
  · rw [if_neg hC, if_neg hC]

end Prod2

section RunProd

variable {N I O M A : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {L : Type} [Fintype L] [DecidableEq L]

lemma run_prod (Q : Circuit F N I O M T) (G : Fin T → SupOp F N N) (H : Fin T → SupOp F A A)
    (ζ : M → ℂ) (σ : Op F (I ⊕ L)) :
    ∃ c : ℂ, (Q.withAncilla A).corruptedRun (fun t => supSum (G t) (H t)) ζ L σ =
      c • Q.corruptedRun G ζ L σ := by
  classical
  let H' : Fin T → SupOp F A A := fun t => if t.val = 0 then initZ A else LinearMap.id
  have hstep : ∀ t, (Q.withAncilla A).step t ζ = supSum (Q.step t ζ) (H' t) := by
    intro t
    simp only [Circuit.withAncilla, H']
    split_ifs <;> rfl
  have hfold : ∀ (l : List (Fin T)) (X : Op F (N ⊕ L)) (Y : Op F A),
      l.foldl (fun Z t => tensorId (supSum (G t) (H t)) L
        (tensorId ((Q.withAncilla A).step t ζ) L Z)) (prodOp X Y) =
      prodOp (l.foldl (fun Z t => tensorId (G t) L (tensorId (Q.step t ζ) L Z)) X)
        (l.foldl (fun Z t => H t (H' t Z)) Y) := by
    intro l
    induction l with
    | nil => intro X Y; rfl
    | cons t l ih =>
      intro X Y
      simp only [List.foldl_cons]
      rw [hstep, prod_step, prod_step, ih]
  refine ⟨Matrix.trace ((List.finRange T).foldl (fun Z t => H t (H' t Z)) (zeroA (A := A))), ?_⟩
  unfold Circuit.corruptedRun
  show ptraceTo ((Q.outE.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L))
      ((List.finRange T).foldl (fun Z t => tensorId (supSum (G t) (H t)) L
        (tensorId ((Q.withAncilla A).step t ζ) L Z))
        (embedZero ((Q.inE.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) σ)) = _
  rw [prod_embed, hfold, prod_ptrace]

end RunProd

section Decomp

variable {N A : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]

lemma liouville_sandwich' {X : Type} [Fintype X] [DecidableEq X] (P R : Op F X)
    (zz ww : (X → F) × (X → F)) :
    liouville (sandwich P R) zz ww = P zz.1 ww.1 * R ww.2 zz.2 := by
  show ((P * (Matrix.single ww.1 ww.2 (1 : ℂ) * R) : Op F X)) zz.1 zz.2 = _
  exact mul_single_mul P R _ _ _ _

lemma supSum_sandwich (P R : Op F N) (S U : Op F A) :
    supSum (sandwich P R) (sandwich S U) = sandwich (opSum P S) (opSum R U) := by
  apply LinearMap.ext
  intro Z
  ext y y'
  rw [sup_apply_eq]
  simp only [liouville_supSum, liouville_sandwich']
  show _ = (opSum P S * (Z * opSum R U)) y y'
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp only [opSum, Matrix.of_apply]
  ring

lemma opSum_pauli' (a b : N → F) (a' b' : A → F) :
    opSum (pauli a b) (pauli a' b') = pauli (Sum.elim a a') (Sum.elim b b') := by
  ext y x
  simp only [opSum, Matrix.of_apply, pauli_apply]
  have hdot : Sum.elim b b' ⬝ᵥ x = b ⬝ᵥ (x ∘ Sum.inl) + b' ⬝ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  by_cases h1 : y ∘ Sum.inl = x ∘ Sum.inl + a
  · by_cases h2 : y ∘ Sum.inr = x ∘ Sum.inr + a'
    · have h : y = x + Sum.elim a a' := by
        funext z
        cases z with
        | inl v => exact congrFun h1 v
        | inr w => exact congrFun h2 w
      rw [if_pos h1, if_pos h2, if_pos h, hdot, traceChar_add]
    · have h : ¬ y = x + Sum.elim a a' := by
        intro h
        apply h2
        funext w
        have := congrFun h (Sum.inr w)
        simpa using this
      rw [if_neg h2, if_neg h, mul_zero]
  · have h : ¬ y = x + Sum.elim a a' := by
      intro h
      apply h1
      funext v
      have := congrFun h (Sum.inl v)
      simpa using this
    rw [if_neg h1, if_neg h, zero_mul]

lemma pauliSup_split_sum (a b a' b' : (N ⊕ A) → F) :
    pauliSup a b a' b' = supSum (pauliSup (a ∘ Sum.inl) (b ∘ Sum.inl) (a' ∘ Sum.inl) (b' ∘ Sum.inl))
      (pauliSup (a ∘ Sum.inr) (b ∘ Sum.inr) (a' ∘ Sum.inr) (b' ∘ Sum.inr)) := by
  unfold pauliSup
  rw [supSum_sandwich, opSum_pauli', opSum_pauli', Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr,
    Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]

/-- The building blocks of an extended fault: Pauli on `N` (supported in `S`) tensor Pauli on `A`. -/
def blocks (S : Finset N) : Set (SupOp F (N ⊕ A) (N ⊕ A)) :=
  {O | ∃ (P : ((N → F) × (N → F)) × ((N → F) × (N → F)))
      (R : ((A → F) × (A → F)) × ((A → F) × (A → F))),
      σSup P ⊆ S ∧ O = supSum (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) (pauliSup R.1.1 R.1.2 R.2.1 R.2.2)}

lemma mem_span_blocks (O : SupOp F (N ⊕ A) (N ⊕ A)) :
    O ∈ Submodule.span ℂ (blocks (A := A)
      (Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp O)) := by
  classical
  set Sset := blocks (F := F) (A := A)
    (Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp O) with hS
  have key : (∑ P, (bSup : Module.Basis _ ℂ (SupOp F (N ⊕ A) (N ⊕ A))).repr O P •
      (bSup : Module.Basis _ ℂ (SupOp F (N ⊕ A) (N ⊕ A))) P) ∈ Submodule.span ℂ Sset := by
    apply Submodule.sum_mem
    intro P _
    by_cases hP : (bSup : Module.Basis _ ℂ (SupOp F (N ⊕ A) (N ⊕ A))).repr O P = 0
    · rw [hP, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      have hsub := supSupp_decomp O P hP
      refine ⟨((P.1.1 ∘ Sum.inl, P.1.2 ∘ Sum.inl), (P.2.1 ∘ Sum.inl, P.2.2 ∘ Sum.inl)),
        ((P.1.1 ∘ Sum.inr, P.1.2 ∘ Sum.inr), (P.2.1 ∘ Sum.inr, P.2.2 ∘ Sum.inr)), ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply hsub
        simp only [σSup, σOp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply] at hv ⊢
        exact hv
      · rw [bSup_apply, pauliSup_split_sum]
  rwa [Module.Basis.sum_repr] at key

end Decomp

section Multi

variable {N' I O M : Type} {T : ℕ} [Fintype N'] [DecidableEq N'] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] {L : Type} [Fintype L] [DecidableEq L]

lemma tensorId_add' {X : Type} [Fintype X] [DecidableEq X] (O₁ O₂ : SupOp F X X) :
    tensorId (O₁ + O₂) L = tensorId O₁ L + tensorId O₂ L := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  simp only [tensorId, supSum, ofLiouville, liouville, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, LinearMap.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma tensorId_smul' {X : Type} [Fintype X] [DecidableEq X] (c : ℂ) (O : SupOp F X X) :
    tensorId (c • O) L = c • tensorId O L := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  simp only [tensorId, supSum, ofLiouville, liouville, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  ring

lemma tensorId_zero' {X : Type} [Fintype X] [DecidableEq X] :
    tensorId (0 : SupOp F X X) L = 0 := by
  have := tensorId_smul' (L := L) (0 : ℂ) (0 : SupOp F X X)
  rw [zero_smul, zero_smul] at this
  exact this

lemma ptraceTo_add {X : Type} [Fintype X] [DecidableEq X] (e : O ↪ X) (P R : Op F X) :
    ptraceTo e (P + R) = ptraceTo e P + ptraceTo e R := by
  classical
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
  split_ifs <;> simp

lemma ptraceTo_smul {X : Type} [Fintype X] [DecidableEq X] (e : O ↪ X) (c : ℂ) (P : Op F X) :
    ptraceTo e (c • P) = c • ptraceTo e P := by
  classical
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
  split_ifs <;> simp

variable {M' : Type}

noncomputable def stepF (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (t : Fin T) (X : Op F (N' ⊕ L)) : Op F (N' ⊕ L) :=
  tensorId (Fa t) L (tensorId (Q'.step t ζ) L X)

noncomputable def foldR (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (l : List (Fin T)) (X : Op F (N' ⊕ L)) : Op F (N' ⊕ L) :=
  l.foldl (fun Z t => stepF Q' ζ Fa t Z) X

lemma foldR_add (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (l : List (Fin T)) (X Y : Op F (N' ⊕ L)) :
    foldR Q' ζ Fa l (X + Y) = foldR Q' ζ Fa l X + foldR Q' ζ Fa l Y := by
  induction l generalizing X Y with
  | nil => rfl
  | cons t l ih =>
    simp only [foldR, List.foldl_cons] at ih ⊢
    rw [show stepF Q' ζ Fa t (X + Y) = stepF Q' ζ Fa t X + stepF Q' ζ Fa t Y by
      simp only [stepF, map_add], ih]

lemma foldR_smul (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (l : List (Fin T)) (c : ℂ) (X : Op F (N' ⊕ L)) :
    foldR Q' ζ Fa l (c • X) = c • foldR Q' ζ Fa l X := by
  induction l generalizing X with
  | nil => rfl
  | cons t l ih =>
    simp only [foldR, List.foldl_cons] at ih ⊢
    rw [show stepF Q' ζ Fa t (c • X) = c • stepF Q' ζ Fa t X by
      simp only [stepF, map_smul], ih]

lemma foldR_update_not_mem (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (k : Fin T) (Z : SupOp F N' N') (l : List (Fin T)) (hk : k ∉ l) (X : Op F (N' ⊕ L)) :
    foldR Q' ζ (Function.update Fa k Z) l X = foldR Q' ζ Fa l X := by
  induction l generalizing X with
  | nil => rfl
  | cons t l ih =>
    rw [List.mem_cons, not_or] at hk
    simp only [foldR, List.foldl_cons] at ih ⊢
    rw [show stepF Q' ζ (Function.update Fa k Z) t X = stepF Q' ζ Fa t X by
      simp only [stepF, Function.update_of_ne (Ne.symm hk.1)], ih hk.2]

lemma foldR_update_lin (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (k : Fin T) (l : List (Fin T)) (hl : l.Nodup) (hk : k ∈ l) (X : Op F (N' ⊕ L))
    (c : ℂ) (Z1 Z2 : SupOp F N' N') :
    foldR Q' ζ (Function.update Fa k (c • Z1 + Z2)) l X =
      c • foldR Q' ζ (Function.update Fa k Z1) l X + foldR Q' ζ (Function.update Fa k Z2) l X := by
  induction l generalizing X with
  | nil => exact absurd hk (List.not_mem_nil)
  | cons t l ih =>
    rw [List.nodup_cons] at hl
    simp only [foldR, List.foldl_cons] at ih ⊢
    by_cases htk : t = k
    · subst htk
      have e : ∀ Z, l.foldl (fun Z' t' => stepF Q' ζ (Function.update Fa t Z) t' Z')
          (stepF Q' ζ (Function.update Fa t Z) t X) =
          foldR Q' ζ Fa l (tensorId Z L (tensorId (Q'.step t ζ) L X)) := by
        intro Z
        have := foldR_update_not_mem Q' ζ Fa t Z l hl.1
          (stepF Q' ζ (Function.update Fa t Z) t X)
        simp only [foldR] at this ⊢
        rw [this]
        simp only [stepF, Function.update_self]
      rw [e, e, e, tensorId_add', tensorId_smul', LinearMap.add_apply, LinearMap.smul_apply,
        foldR_add, foldR_smul]
    · have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm htk
        · exact h
      have e : ∀ Z, stepF Q' ζ (Function.update Fa k Z) t X = stepF Q' ζ Fa t X := by
        intro Z
        simp only [stepF, Function.update_of_ne htk]
      rw [e, e, e]
      exact ih hl.2 hk' _

lemma run_eq (Q' : Circuit F N' I O M' T) (Fa : Fin T → SupOp F N' N') (ζ : M' → ℂ)
    (σ : Op F (I ⊕ L)) :
    Q'.corruptedRun Fa ζ L σ = ptraceTo (Q'.outE.sumMap (Function.Embedding.refl L))
      (foldR Q' ζ Fa (List.finRange T) (embedZero (Q'.inE.sumMap (Function.Embedding.refl L)) σ)) :=
  rfl

lemma run_span (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (σ : Op F (I ⊕ L))
    (B : Fin T → Set (SupOp F N' N')) (W : Submodule ℂ (Op F (O ⊕ L)))
    (hB : ∀ G : Fin T → SupOp F N' N', (∀ t, G t ∈ B t) → Q'.corruptedRun G ζ L σ ∈ W)
    (Fa : Fin T → SupOp F N' N') (hFa : ∀ t, Fa t ∈ Submodule.span ℂ (B t)) :
    Q'.corruptedRun Fa ζ L σ ∈ W := by
  classical
  -- linearity of the run in one fault position
  have hlin : ∀ (G : Fin T → SupOp F N' N') (k : Fin T) (c : ℂ) (Z1 Z2 : SupOp F N' N'),
      Q'.corruptedRun (Function.update G k (c • Z1 + Z2)) ζ L σ =
        c • Q'.corruptedRun (Function.update G k Z1) ζ L σ +
          Q'.corruptedRun (Function.update G k Z2) ζ L σ := by
    intro G k c Z1 Z2
    rw [run_eq, run_eq, run_eq, foldR_update_lin Q' ζ G k _ (List.nodup_finRange T)
      (List.mem_finRange k), ptraceTo_add, ptraceTo_smul]
  have hzero : ∀ (G : Fin T → SupOp F N' N') (k : Fin T),
      Q'.corruptedRun (Function.update G k 0) ζ L σ = 0 := by
    intro G k
    have h1 := hlin G k 1 0 0
    rw [smul_zero, add_zero, one_smul] at h1
    have h2 : Q'.corruptedRun (Function.update G k 0) ζ L σ +
        Q'.corruptedRun (Function.update G k 0) ζ L σ =
        Q'.corruptedRun (Function.update G k 0) ζ L σ + 0 := by
      rw [add_zero]
      exact h1.symm
    exact add_left_cancel h2
  have key : ∀ k : ℕ, ∀ G : Fin T → SupOp F N' N', (∀ t, G t ∈ Submodule.span ℂ (B t)) →
      (∀ t : Fin T, k ≤ t.val → G t ∈ B t) → Q'.corruptedRun G ζ L σ ∈ W := by
    intro k
    induction k with
    | zero => intro G _ hG; exact hB G (fun t => hG t (Nat.zero_le _))
    | succ k ih =>
      intro G hspan hG
      by_cases hk : k < T
      · set t0 : Fin T := ⟨k, hk⟩ with ht0
        have hG0 : G = Function.update G t0 (G t0) := (Function.update_eq_self t0 G).symm
        rw [hG0]
        suffices hsuf : ∀ Z ∈ Submodule.span ℂ (B t0),
            Q'.corruptedRun (Function.update G t0 Z) ζ L σ ∈ W from hsuf _ (hspan t0)
        intro Z hZspan
        induction hZspan using Submodule.span_induction with
        | mem Z hZ =>
          apply ih
          · intro t
            by_cases ht : t = t0
            · subst ht
              rw [Function.update_self]
              exact Submodule.subset_span hZ
            · rw [Function.update_of_ne ht]
              exact hspan t
          · intro t hkt
            by_cases ht : t = t0
            · subst ht
              rw [Function.update_self]
              exact hZ
            · rw [Function.update_of_ne ht]
              apply hG
              have : t.val ≠ k := fun h => ht (Fin.ext h)
              omega
        | zero =>
          rw [hzero]
          exact W.zero_mem
        | add Z1 Z2 _ _ h1 h2 =>
          have := hlin G t0 1 Z1 Z2
          rw [one_smul, one_smul] at this
          rw [this]
          exact W.add_mem h1 h2
        | smul c Z _ h =>
          have := hlin G t0 c Z 0
          rw [add_zero, hzero, add_zero] at this
          rw [this]
          exact W.smul_mem c h
      · apply ih G hspan
        intro t hkt
        exact absurd t.isLt (by omega)
  exact key T Fa hFa (fun t ht => absurd t.isLt (by omega))

end Multi

end G330



namespace G331

open G330 L317

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section LiftProd

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (ι : V ↪ N)
  {L : Type} [Fintype L] [DecidableEq L]

abbrev Cm := {v : N // v ∉ Set.range ι}

noncomputable instance : Fintype (Cm ι) := by classical exact Subtype.fintype _

noncomputable def invι (v : N) (h : v ∈ Set.range ι) : V := (Equiv.ofInjective ι ι.injective).symm ⟨v, h⟩

lemma ι_invι (v : N) (h : v ∈ Set.range ι) : ι (invι ι v h) = v := by
  unfold invι
  have := Equiv.apply_ofInjective_symm ι.injective ⟨v, h⟩
  exact this

lemma invι_ι (w : V) : invι ι (ι w) ⟨w, rfl⟩ = w := by
  unfold invι
  exact Equiv.ofInjective_symm_apply ι.injective w

def cN (y : N → F) : Cm ι → F := fun c => y c.1

def nlS (y : (N ⊕ L) → F) : (V ⊕ L) → F := Sum.elim ((y ∘ Sum.inl) ∘ ι) (y ∘ Sum.inr)
def cS (y : (N ⊕ L) → F) : Cm ι → F := fun c => y (Sum.inl c.1)

def prodOpS (X : Op F (V ⊕ L)) (Y : Op F (Cm ι)) : Op F (N ⊕ L) :=
  Matrix.of fun y y' => X (nlS ι y) (nlS ι y') * Y (cS ι y) (cS ι y')

open Classical in
noncomputable def glueN (u : V → F) (c : Cm ι → F) : N → F :=
  fun v => if h : v ∈ Set.range ι then u (invι ι v h) else c ⟨v, h⟩

lemma glueN_ι (u : V → F) (c : Cm ι → F) : glueN ι u c ∘ ι = u := by
  classical
  funext w
  simp only [glueN, Function.comp_apply]
  rw [dif_pos ⟨w, rfl⟩, invι_ι]

lemma glueN_c (u : V → F) (c : Cm ι → F) : cN ι (glueN ι u c) = c := by
  classical
  funext c'
  simp only [cN, glueN]
  rw [dif_neg c'.2]

lemma glueN_eta (y : N → F) : glueN ι (y ∘ ι) (cN ι y) = y := by
  classical
  funext v
  simp only [glueN, Function.comp_apply, cN]
  split_ifs with h
  · rw [ι_invι]
  · rfl

noncomputable def raS : (((N ⊕ L) → F)) ≃ (((V ⊕ L) → F) × (Cm ι → F)) where
  toFun y := (nlS ι y, cS ι y)
  invFun p := Sum.elim (glueN ι (p.1 ∘ Sum.inl) p.2) (p.1 ∘ Sum.inr)
  left_inv y := by
    funext z
    cases z with
    | inl v =>
      show glueN ι ((nlS ι y) ∘ Sum.inl) (cS ι y) v = y (Sum.inl v)
      have := congrFun (glueN_eta ι (y ∘ Sum.inl)) v
      exact this
    | inr l => rfl
  right_inv p := by
    obtain ⟨u, c⟩ := p
    ext z
    · cases z with
      | inl w =>
        show glueN ι (u ∘ Sum.inl) c (ι w) = u (Sum.inl w)
        exact congrFun (glueN_ι ι (u ∘ Sum.inl) c) w
      | inr l => rfl
    · show glueN ι (u ∘ Sum.inl) c z.1 = c z
      exact congrFun (glueN_c ι (u ∘ Sum.inl) c) z

lemma sum_raS {M : Type} [AddCommMonoid M] (h : ((V ⊕ L) → F) → (Cm ι → F) → M) :
    ∑ x : (N ⊕ L) → F, h (nlS ι x) (cS ι x) = ∑ u, ∑ c, h u c := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (raS (F := F) ι (L := L)) _ _ (fun x => rfl)

lemma sum_raS2 {M : Type} [AddCommMonoid M]
    (f : ((V ⊕ L) → F) → (Cm ι → F) → ((V ⊕ L) → F) → (Cm ι → F) → M) :
    ∑ x : (N ⊕ L) → F, ∑ x' : (N ⊕ L) → F, f (nlS ι x) (cS ι x) (nlS ι x') (cS ι x') =
      ∑ u, ∑ c, ∑ u', ∑ c', f u c u' c' := by
  have h1 : ∀ u c, ∑ x' : (N ⊕ L) → F, f u c (nlS ι x') (cS ι x') = ∑ u', ∑ c', f u c u' c' :=
    fun u c => sum_raS ι (f u c)
  calc ∑ x : (N ⊕ L) → F, ∑ x' : (N ⊕ L) → F, f (nlS ι x) (cS ι x) (nlS ι x') (cS ι x')
      = ∑ x : (N ⊕ L) → F, ∑ u', ∑ c', f (nlS ι x) (cS ι x) u' c' := by simp only [h1]
    _ = _ := sum_raS ι (fun u c => ∑ u', ∑ c', f u c u' c')

/-- A superoperator on `N` acting as `G` on `ι(V)` and `H` on the complement. -/
noncomputable def placeS (G : SupOp F V V) (H : SupOp F (Cm ι) (Cm ι)) : SupOp F N N :=
  ofLiouville fun yy xx =>
    liouville G (yy.1 ∘ ι, yy.2 ∘ ι) (xx.1 ∘ ι, xx.2 ∘ ι) *
      liouville H (cN ι yy.1, cN ι yy.2) (cN ι xx.1, cN ι xx.2)

lemma liouville_placeS (G : SupOp F V V) (H : SupOp F (Cm ι) (Cm ι)) (yy xx) :
    liouville (placeS ι G H) yy xx =
      liouville G (yy.1 ∘ ι, yy.2 ∘ ι) (xx.1 ∘ ι, xx.2 ∘ ι) *
        liouville H (cN ι yy.1, cN ι yy.2) (cN ι xx.1, cN ι xx.2) := by
  have := liouville_ofLiouville (F := F) (X := N) (Y := N) (fun yy xx =>
    liouville G (yy.1 ∘ ι, yy.2 ∘ ι) (xx.1 ∘ ι, xx.2 ∘ ι) *
      liouville H (cN ι yy.1, cN ι yy.2) (cN ι xx.1, cN ι xx.2))
  exact congrFun (congrFun this yy) xx

lemma prod_stepS (G : SupOp F V V) (H : SupOp F (Cm ι) (Cm ι)) (X : Op F (V ⊕ L))
    (Y : Op F (Cm ι)) :
    tensorId (placeS ι G H) L (prodOpS ι X Y) = prodOpS ι (tensorId G L X) (H Y) := by
  ext y y'
  rw [tensorId_apply']
  simp only [liouville_placeS]
  set Φ : ((V ⊕ L) → F) → ((V ⊕ L) → F) → ℂ := fun u u' =>
    liouville G ((nlS ι y) ∘ Sum.inl, (nlS ι y') ∘ Sum.inl) (u ∘ Sum.inl, u' ∘ Sum.inl) *
      (if u ∘ Sum.inr = (nlS ι y) ∘ Sum.inr ∧ u' ∘ Sum.inr = (nlS ι y') ∘ Sum.inr then 1 else 0) *
        X u u' with hΦ
  set Ψ : (Cm ι → F) → (Cm ι → F) → ℂ := fun a a' =>
    liouville H (cS ι y, cS ι y') (a, a') * Y a a' with hΨ
  have hfac : ∀ x x' : (N ⊕ L) → F,
      liouville G ((y ∘ Sum.inl) ∘ ι, (y' ∘ Sum.inl) ∘ ι) ((x ∘ Sum.inl) ∘ ι, (x' ∘ Sum.inl) ∘ ι) *
        liouville H (cN ι (y ∘ Sum.inl), cN ι (y' ∘ Sum.inl)) (cN ι (x ∘ Sum.inl), cN ι (x' ∘ Sum.inl)) *
        (if x ∘ Sum.inr = y ∘ Sum.inr ∧ x' ∘ Sum.inr = y' ∘ Sum.inr then 1 else 0) *
        prodOpS ι X Y x x' = Φ (nlS ι x) (nlS ι x') * Ψ (cS ι x) (cS ι x') := by
    intro x x'
    simp only [hΦ, hΨ, prodOpS, Matrix.of_apply]
    rw [show (nlS ι x) ∘ Sum.inr = x ∘ Sum.inr from rfl,
      show (nlS ι y) ∘ Sum.inr = y ∘ Sum.inr from rfl,
      show (nlS ι x') ∘ Sum.inr = x' ∘ Sum.inr from rfl,
      show (nlS ι y') ∘ Sum.inr = y' ∘ Sum.inr from rfl]
    have e1 : ∀ z : (N ⊕ L) → F, (nlS ι z) ∘ Sum.inl = (z ∘ Sum.inl) ∘ ι := fun z => rfl
    have e2 : ∀ z : (N ⊕ L) → F, cS ι z = cN ι (z ∘ Sum.inl) := fun z => rfl
    simp only [e1, e2]
    ring
  simp only [hfac]
  have h2 := sum_raS2 (M := ℂ) ι (L := L) (fun u a u' a' => Φ u u' * Ψ a a')
  try simp only [] at h2
  rw [h2]
  have hR : prodOpS ι (tensorId G L X) (H Y) y y' =
      (∑ u, ∑ u', Φ u u') * (∑ a, ∑ a', Ψ a a') := by
    simp only [prodOpS, Matrix.of_apply]
    rw [tensorId_apply', sup_apply_eq H Y (cS ι y) (cS ι y')]
  rw [hR, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Finset.sum_mul_sum]

end LiftProd

section LiftProd2

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (ι : V ↪ N)
  {L : Type} [Fintype L] [DecidableEq L]

lemma ofLiouville_liouville {X : Type} [Fintype X] [DecidableEq X] (O : SupOp F X X) :
    ofLiouville (liouville O) = O := by
  apply LinearMap.ext
  intro Z
  ext y y'
  show (∑ x, ∑ x', liouville O (y, y') (x, x') * Z x x') = O Z y y'
  rw [sup_apply_eq O Z y y']

lemma liouville_initZ {X : Type} [Fintype X] [DecidableEq X] (yy xx : (X → F) × (X → F)) :
    liouville (initZ (F := F) X) yy xx = if yy.1 = 0 ∧ yy.2 = 0 ∧ xx.1 = xx.2 then 1 else 0 := by
  have := liouville_ofLiouville (F := F) (X := X) (Y := X)
    (fun yy xx => if yy.1 = 0 ∧ yy.2 = 0 ∧ xx.1 = xx.2 then (1 : ℂ) else 0)
  exact congrFun (congrFun this yy) xx

lemma liftStep_eq (b : Bool) (O : SupOp F V V) :
    liftStep ι b O = placeS ι O (if b then initZ (Cm ι) else LinearMap.id) := by
  classical
  unfold liftStep placeS
  congr 1
  funext yy xx
  congr 1
  cases b with
  | true =>
    simp only [if_true]
    rw [liouville_initZ]
    have hiff : (∀ v, v ∉ Set.range ι → yy.1 v = 0 ∧ yy.2 v = 0 ∧ xx.1 v = xx.2 v) ↔
        (cN ι yy.1 = 0 ∧ cN ι yy.2 = 0 ∧ cN ι xx.1 = cN ι xx.2) := by
      constructor
      · intro h
        refine ⟨funext fun c => (h c.1 c.2).1, funext fun c => (h c.1 c.2).2.1,
          funext fun c => (h c.1 c.2).2.2⟩
      · rintro ⟨h1, h2, h3⟩ v hv
        exact ⟨congrFun h1 ⟨v, hv⟩, congrFun h2 ⟨v, hv⟩, congrFun h3 ⟨v, hv⟩⟩
    by_cases h : ∀ v, v ∉ Set.range ι → yy.1 v = 0 ∧ yy.2 v = 0 ∧ xx.1 v = xx.2 v
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [liouville_id']
    have hiff : (∀ v, v ∉ Set.range ι → yy.1 v = xx.1 v ∧ yy.2 v = xx.2 v) ↔
        (cN ι xx.1 = cN ι yy.1 ∧ cN ι xx.2 = cN ι yy.2) := by
      constructor
      · intro h
        exact ⟨funext fun c => (h c.1 c.2).1.symm, funext fun c => (h c.1 c.2).2.symm⟩
      · rintro ⟨h1, h2⟩ v hv
        exact ⟨(congrFun h1 ⟨v, hv⟩).symm, (congrFun h2 ⟨v, hv⟩).symm⟩
    by_cases h : ∀ v, v ∉ Set.range ι → yy.1 v = xx.1 v ∧ yy.2 v = xx.2 v
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma dot_splitN (b x : N → F) : b ⬝ᵥ x = (b ∘ ι) ⬝ᵥ (x ∘ ι) + cN ι b ⬝ᵥ cN ι x := by
  classical
  simp only [dotProduct, cN, Function.comp_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ Set.range ι) (fun v => b v * x v)]
  congr 1
  convert (Fintype.sum_equiv (Equiv.ofInjective ι ι.injective) (fun w => b (ι w) * x (ι w))
    (fun v : {v // v ∈ Set.range ι} => b v.1 * x v.1) (fun w => rfl)).symm

lemma eq_splitN (y z : N → F) : y = z ↔ (y ∘ ι = z ∘ ι ∧ cN ι y = cN ι z) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← glueN_eta ι y, ← glueN_eta ι z, h1, h2]

lemma pauli_splitN (a b y x : N → F) :
    pauli a b y x = pauli (a ∘ ι) (b ∘ ι) (y ∘ ι) (x ∘ ι) * pauli (cN ι a) (cN ι b) (cN ι y) (cN ι x) := by
  simp only [pauli_apply]
  have h1 : (y = x + a) ↔ (y ∘ ι = x ∘ ι + a ∘ ι ∧ cN ι y = cN ι x + cN ι a) := by
    rw [eq_splitN ι]
    rfl
  rw [dot_splitN ι, traceChar_add]
  by_cases h : y = x + a
  · rw [if_pos h, if_pos (h1.mp h).1, if_pos (h1.mp h).2]
  · rw [if_neg h]
    by_cases h' : y ∘ ι = x ∘ ι + a ∘ ι
    · rw [if_pos h', if_neg (fun h'' => h (h1.mpr ⟨h', h''⟩)), mul_zero]
    · rw [if_neg h', zero_mul]

lemma pauliSup_splitN (a b a' b' : N → F) :
    pauliSup a b a' b' = placeS ι (pauliSup (a ∘ ι) (b ∘ ι) (a' ∘ ι) (b' ∘ ι))
      (pauliSup (cN ι a) (cN ι b) (cN ι a') (cN ι b')) := by
  rw [← ofLiouville_liouville (pauliSup a b a' b')]
  unfold placeS
  congr 1
  funext yy xx
  simp only [pauliSup, liouville_sandwich']
  rw [pauli_splitN ι a b, pauli_splitN ι a' b']
  ring

noncomputable def zeroC : Op F (Cm ι) := Matrix.of fun y y' => if y = 0 ∧ y' = 0 then 1 else 0

lemma comp_eS {J : Type} (e : J ↪ V) (y : (N ⊕ L) → F) :
    y ∘ ((e.trans ι).sumMap (Function.Embedding.refl L)) =
      (nlS ι y) ∘ (e.sumMap (Function.Embedding.refl L)) := by
  funext z
  cases z <;> rfl

lemma off_range_iffS {J : Type} (e : J ↪ V) (P : F → F → Prop) (y y' : (N ⊕ L) → F) :
    (∀ v, v ∉ Set.range ((e.trans ι).sumMap (Function.Embedding.refl L)) → P (y v) (y' v)) ↔
    (∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → P (nlS ι y w) (nlS ι y' w)) ∧
      (∀ c : Cm ι, P (cS ι y c) (cS ι y' c)) := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun c => ?_⟩
    · rcases w with w0 | l
      · apply h (Sum.inl (ι w0))
        rintro ⟨z, hz⟩
        apply hw
        cases z with
        | inl j =>
          simp only [Function.Embedding.coe_sumMap, Sum.map_inl, Function.Embedding.trans_apply,
            Sum.inl.injEq] at hz
          exact ⟨Sum.inl j, by simp [ι.injective hz]⟩
        | inr l => simp at hz
      · exact absurd ⟨Sum.inr l, rfl⟩ hw
    · apply h (Sum.inl c.1)
      rintro ⟨z, hz⟩
      cases z with
      | inl j =>
        simp only [Function.Embedding.coe_sumMap, Sum.map_inl, Function.Embedding.trans_apply,
          Sum.inl.injEq] at hz
        exact c.2 ⟨e j, hz⟩
      | inr l => simp at hz
  · rintro ⟨h1, h2⟩ v hv
    rcases v with n | l
    · by_cases hn : n ∈ Set.range ι
      · obtain ⟨w0, rfl⟩ := hn
        apply h1 (Sum.inl w0)
        rintro ⟨z, hz⟩
        apply hv
        cases z with
        | inl j =>
          simp only [Function.Embedding.coe_sumMap, Sum.map_inl, Function.Embedding.refl_apply,
            Sum.inl.injEq] at hz
          exact ⟨Sum.inl j, by simp [hz]⟩
        | inr l => simp at hz
      · exact h2 ⟨n, hn⟩
    · exact absurd ⟨Sum.inr l, rfl⟩ hv

lemma prod_embedS {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ V) (σ : Op F (J ⊕ L)) :
    embedZero ((e.trans ι).sumMap (Function.Embedding.refl L)) σ =
      prodOpS ι (embedZero (e.sumMap (Function.Embedding.refl L)) σ) (zeroC ι) := by
  classical
  ext y y'
  simp only [embedZero, prodOpS, zeroC, Matrix.of_apply, comp_eS]
  have hc := off_range_iffS ι (L := L) e (fun p q => p = 0 ∧ q = 0) y y'
  try simp only at hc
  have hA : (∀ c : Cm ι, cS ι y c = 0 ∧ cS ι y' c = 0) ↔ (cS ι y = 0 ∧ cS ι y' = 0) := by
    constructor
    · intro h
      exact ⟨funext fun a => (h a).1, funext fun a => (h a).2⟩
    · rintro ⟨h1, h2⟩ a
      exact ⟨congrFun h1 a, congrFun h2 a⟩
  by_cases h1 : ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) →
      nlS ι y w = 0 ∧ nlS ι y' w = 0
  · by_cases h2 : cS ι y = 0 ∧ cS ι y' = 0
    · rw [if_pos (hc.mpr ⟨h1, hA.mpr h2⟩), if_pos h1, if_pos h2]
      ring
    · rw [if_neg (fun h => h2 (hA.mp (hc.mp h).2)), if_neg h2]
      ring
  · rw [if_neg (fun h => h1 (hc.mp h).1), if_neg h1]
    ring

set_option maxHeartbeats 1000000 in
lemma prod_ptraceS {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ V) (X : Op F (V ⊕ L))
    (Y : Op F (Cm ι)) :
    ptraceTo ((e.trans ι).sumMap (Function.Embedding.refl L)) (prodOpS ι X Y) =
      Matrix.trace Y • ptraceTo (e.sumMap (Function.Embedding.refl L)) X := by
  classical
  ext b b'
  simp only [ptraceTo, prodOpS, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, comp_eS]
  have hc : ∀ y y' : (N ⊕ L) → F, (∀ v, v ∉ Set.range ((e.trans ι).sumMap
      (Function.Embedding.refl L)) → y v = y' v) ↔
      (∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nlS ι y w = nlS ι y' w) ∧
        cS ι y = cS ι y' := by
    intro y y'
    rw [off_range_iffS ι (L := L) e (fun p q => p = q) y y']
    exact ⟨fun h => ⟨h.1, funext h.2⟩, fun h => ⟨h.1, fun a => congrFun h.2 a⟩⟩
  have hsum := sum_raS2 (M := ℂ) ι (L := L) (fun u a u' a' =>
    if (u ∘ e.sumMap (Function.Embedding.refl L) = b ∧ u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
      ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w) ∧ a = a'
    then X u u' * Y a a' else 0)
  have hpt : ∀ y y' : (N ⊕ L) → F,
      (if (nlS ι y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nlS ι y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans ι).sumMap (Function.Embedding.refl L)) →
          y v = y' v then X (nlS ι y) (nlS ι y') * Y (cS ι y) (cS ι y') else 0) =
      (if ((nlS ι y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nlS ι y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nlS ι y w = nlS ι y' w) ∧
          cS ι y = cS ι y'
      then X (nlS ι y) (nlS ι y') * Y (cS ι y) (cS ι y') else 0) := by
    intro y y'
    have hiff : ((nlS ι y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nlS ι y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans ι).sumMap (Function.Embedding.refl L)) →
          y v = y' v) ↔ (((nlS ι y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nlS ι y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nlS ι y w = nlS ι y' w) ∧
          cS ι y = cS ι y') := by
      rw [hc y y']
      tauto
    by_cases h : (nlS ι y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nlS ι y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans ι).sumMap (Function.Embedding.refl L)) →
          y v = y' v
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp only [hpt]
  rw [hsum]
  have hcol : ∀ (u : (V ⊕ L) → F) (a : Cm ι → F) (u' : (V ⊕ L) → F),
      ∑ a' : Cm ι → F, (if (u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w) ∧ a = a'
        then X u u' * Y a a' else 0) =
      (if u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
        then X u u' else 0) * Y a a := by
    intro u a u'
    rw [Finset.sum_eq_single a]
    · by_cases hC : u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
          u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
          ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
      · rw [if_pos ⟨hC, rfl⟩, if_pos hC]
      · rw [if_neg (fun h => hC h.1), if_neg hC, zero_mul]
    · intro a' _ ha'
      rw [if_neg (fun h => ha' h.2.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hcol]
  rw [Matrix.trace, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u' _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Matrix.diag_apply]
  by_cases hC : u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
      u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
      ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
  · rw [if_pos hC, if_pos hC]
  · rw [if_neg hC, if_neg hC]

end LiftProd2

section LiftRun

variable {N V I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {L : Type} [Fintype L] [DecidableEq L]

lemma run_liftProd (Q : Circuit F V I O M T) (ι : V ↪ N) (G : Fin T → SupOp F V V)
    (H : Fin T → SupOp F (Cm ι) (Cm ι)) (ζ : M → ℂ) (σ : Op F (I ⊕ L)) :
    ∃ c : ℂ, (Q.lift ι).corruptedRun (fun t => placeS ι (G t) (H t)) ζ L σ =
      c • Q.corruptedRun G ζ L σ := by
  classical
  let H' : Fin T → SupOp F (Cm ι) (Cm ι) := fun t =>
    if decide (t.val = 0) then initZ (Cm ι) else LinearMap.id
  have hstep : ∀ t, (Q.lift ι).step t ζ = placeS ι (Q.step t ζ) (H' t) := by
    intro t
    show liftStep ι (decide (t.val = 0)) (Q.step t ζ) = _
    rw [liftStep_eq]
  have hfold : ∀ (l : List (Fin T)) (X : Op F (V ⊕ L)) (Y : Op F (Cm ι)),
      l.foldl (fun Z t => tensorId (placeS ι (G t) (H t)) L
        (tensorId ((Q.lift ι).step t ζ) L Z)) (prodOpS ι X Y) =
      prodOpS ι (l.foldl (fun Z t => tensorId (G t) L (tensorId (Q.step t ζ) L Z)) X)
        (l.foldl (fun Z t => H t (H' t Z)) Y) := by
    intro l
    induction l with
    | nil => intro X Y; rfl
    | cons t l ih =>
      intro X Y
      simp only [List.foldl_cons]
      rw [hstep, prod_stepS, prod_stepS, ih]
  refine ⟨Matrix.trace ((List.finRange T).foldl (fun Z t => H t (H' t Z)) (zeroC ι)), ?_⟩
  unfold Circuit.corruptedRun
  show ptraceTo ((Q.outE.trans ι).sumMap (Function.Embedding.refl L))
      ((List.finRange T).foldl (fun Z t => tensorId (placeS ι (G t) (H t)) L
        (tensorId ((Q.lift ι).step t ζ) L Z))
        (embedZero ((Q.inE.trans ι).sumMap (Function.Embedding.refl L)) σ)) = _
  rw [prod_embedS, hfold, prod_ptraceS]

/-- Lifted circuits inherit any "Pauli-fault-closed" property of the original circuit. -/
lemma liftGen (Q : Circuit F V I O M T) (ι : V ↪ N) (Erun : Set (Finset (V × Fin T)))
    (σ : Op F (I ⊕ L)) (ζ : M → ℂ) (W : Submodule ℂ (Op F (O ⊕ L)))
    (hW : ∀ G : Fin T → SupOp F V V, IsAvoidingFault Erun G → Q.corruptedRun G ζ L σ ∈ W)
    (Fa : Fin T → SupOp F N N) (m : Fin T → ℕ) (α : ∀ t, Fin (m t) → ℂ)
    (P : ∀ t, Fin (m t) → SupOp F N N) (hP : ∀ t i, IsPauliSup (P t i))
    (hFa : ∀ t, Fa t = ∑ i, α t i • P t i)
    (havoid : ∀ idx : ∀ t, Fin (m t), ∀ e ∈ Erun,
      ¬ (e.image (fun p => (ι p.1, p.2)) ⊆ faultSupp (fun t => P t (idx t)))) :
    (Q.lift ι).corruptedRun Fa ζ L σ ∈ W := by
  classical
  apply run_span (Q.lift ι) ζ σ (fun t => Set.range (P t)) W _ Fa
  · intro t
    rw [hFa t]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro G hG
    choose idx hidx using hG
    choose a b a' b' hab using fun t => hP t (idx t)
    have hGe : G = fun t => placeS ι (pauliSup (a t ∘ ι) (b t ∘ ι) (a' t ∘ ι) (b' t ∘ ι))
        (pauliSup (cN ι (a t)) (cN ι (b t)) (cN ι (a' t)) (cN ι (b' t))) := by
      funext t
      rw [← hidx t, hab t, pauliSup_splitN ι]
    rw [hGe]
    obtain ⟨c, hc⟩ := run_liftProd Q ι (fun t => pauliSup (a t ∘ ι) (b t ∘ ι) (a' t ∘ ι) (b' t ∘ ι))
      (fun t => pauliSup (cN ι (a t)) (cN ι (b t)) (cN ι (a' t)) (cN ι (b' t))) ζ σ
    rw [hc]
    apply Submodule.smul_mem
    apply hW
    refine ⟨fun _ => 1, fun _ _ => 1,
      fun t _ => pauliSup (a t ∘ ι) (b t ∘ ι) (a' t ∘ ι) (b' t ∘ ι),
      fun t _ => ⟨_, _, _, _, rfl⟩, fun t => by simp, fun idx' => ?_⟩
    intro e he hsub
    apply havoid idx e he
    intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have h1 := hsub hq
    simp only [faultSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    rw [supSupp_pauliSup ((((a q.2 ∘ ι), (b q.2 ∘ ι)), ((a' q.2 ∘ ι), (b' q.2 ∘ ι))))] at h1
    rw [hab q.2, supSupp_pauliSup ((((a q.2), (b q.2)), ((a' q.2), (b' q.2))))]
    simp only [σSup, σOp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at h1 ⊢
    exact h1

end LiftRun

section Absorb

variable {N V I M : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {L : Type} [Fintype L] [DecidableEq L]

def rc {J : Type} (e0 : J ↪ V) (w : V → F) : {v // v ∉ Set.range e0} → F := fun s => w s.1

lemma eq_split_rc {J : Type} (e0 : J ↪ V) (z z' : V → F) :
    z = z' ↔ (z ∘ e0 = z' ∘ e0 ∧ rc e0 z = rc e0 z') := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext v
    by_cases hv : v ∈ Set.range e0
    · obtain ⟨j, rfl⟩ := hv
      exact congrFun h1 j
    · exact congrFun h2 ⟨v, hv⟩

/-- The Liouville matrix of a step that applies `Init` outside the input qudits. -/
lemma lio_init (e0 : I ↪ V) (O : SupOp F V V) (α : {v // v ∉ Set.range e0} → Bool)
    (O' : SupOp F I I) (hO : ∀ A B, O (joinOp e0 A B) = joinOp e0 (O' A) (Matrix.trace B • initState α))
    (u u' w w' : V → F) :
    liouville O (u, u') (w, w') =
      O' (Matrix.single (w ∘ e0) (w' ∘ e0) 1) (u ∘ e0) (u' ∘ e0) *
        ((if rc e0 w = rc e0 w' then 1 else 0) * initState α (rc e0 u) (rc e0 u')) := by
  classical
  have hsingle : (Matrix.single w w' (1 : ℂ) : Op F V) =
      joinOp e0 (Matrix.single (w ∘ e0) (w' ∘ e0) 1) (Matrix.single (rc e0 w) (rc e0 w') 1) := by
    ext y y'
    simp only [joinOp, Matrix.of_apply, Matrix.single_apply]
    change (if w = y ∧ w' = y' then (1 : ℂ) else 0) =
      (if w ∘ e0 = y ∘ e0 ∧ w' ∘ e0 = y' ∘ e0 then 1 else 0) *
        (if rc e0 w = rc e0 y ∧ rc e0 w' = rc e0 y' then 1 else 0)
    by_cases hA : w = y ∧ w' = y'
    · rw [if_pos hA]
      obtain ⟨rfl, rfl⟩ := hA
      simp
    · rw [if_neg hA]
      by_cases hB : w ∘ e0 = y ∘ e0 ∧ w' ∘ e0 = y' ∘ e0
      · rw [if_pos hB]
        have hC : ¬ (rc e0 w = rc e0 y ∧ rc e0 w' = rc e0 y') := fun hC =>
          hA ⟨(eq_split_rc e0 w y).mpr ⟨hB.1, hC.1⟩, (eq_split_rc e0 w' y').mpr ⟨hB.2, hC.2⟩⟩
        rw [if_neg hC, mul_zero]
      · rw [if_neg hB, zero_mul]
  show (O (Matrix.single w w' (1 : ℂ))) u u' = _
  rw [hsingle, hO]
  simp only [joinOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply]
  change _ * ((∑ b, (Matrix.single (rc e0 w) (rc e0 w') (1 : ℂ)) b b) *
    initState α (rc e0 u) (rc e0 u')) = _
  congr 2
  rw [Finset.sum_eq_single (rc e0 w)]
  · by_cases h : rc e0 w = rc e0 w'
    · simp [h, Matrix.single_apply]
    · simp [h, Ne.symm h, Matrix.single_apply]
  · intro b _ hb
    simp [Matrix.single_apply, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Absorb

section Absorb2

variable {N V I : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {L : Type} [Fintype L] [DecidableEq L]

lemma not_mem_range_e_iff (ι : V ↪ N) (e0 : I ↪ V) (v : N ⊕ L) :
    v ∉ Set.range ((e0.trans ι).sumMap (Function.Embedding.refl L)) ↔
      ∃ n, v = Sum.inl n ∧ n ∉ Set.range (e0.trans ι) := by
  constructor
  · intro h
    rcases v with n | l
    · refine ⟨n, rfl, fun hn => h ?_⟩
      obtain ⟨j, rfl⟩ := hn
      exact ⟨Sum.inl j, rfl⟩
    · exact absurd ⟨Sum.inr l, rfl⟩ h
  · rintro ⟨n, rfl, hn⟩ ⟨z, hz⟩
    cases z with
    | inl j =>
      apply hn
      exact ⟨j, by simpa [Function.Embedding.coe_sumMap] using hz⟩
    | inr l => simp [Function.Embedding.coe_sumMap] at hz

lemma offE_iff (ι : V ↪ N) (e0 : I ↪ V) (y y' : (N ⊕ L) → F) :
    (∀ v, v ∉ Set.range ((e0.trans ι).sumMap (Function.Embedding.refl L)) → y v = y' v) ↔
      (rc e0 ((y ∘ Sum.inl) ∘ ι) = rc e0 ((y' ∘ Sum.inl) ∘ ι) ∧
        cN ι (y ∘ Sum.inl) = cN ι (y' ∘ Sum.inl)) := by
  constructor
  · intro h
    refine ⟨funext fun s => ?_, funext fun c => ?_⟩
    · apply h
      rw [not_mem_range_e_iff]
      refine ⟨ι s.1, rfl, ?_⟩
      rintro ⟨j, hj⟩
      apply s.2
      exact ⟨j, ι.injective hj⟩
    · apply h
      rw [not_mem_range_e_iff]
      refine ⟨c.1, rfl, ?_⟩
      rintro ⟨j, hj⟩
      exact c.2 ⟨e0 j, hj⟩
  · rintro ⟨h1, h2⟩ v hv
    rw [not_mem_range_e_iff] at hv
    obtain ⟨n, rfl, hn⟩ := hv
    by_cases hι : n ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hι
      have hw : w ∉ Set.range e0 := by
        rintro ⟨j, rfl⟩
        exact hn ⟨j, rfl⟩
      exact congrFun h1 ⟨w, hw⟩
    · exact congrFun h2 ⟨n, hι⟩

open Classical in
noncomputable def zx (e : (I ⊕ L) ↪ (N ⊕ L)) (y : (N ⊕ L) → F) : (N ⊕ L) → F :=
  fun v => if v ∈ Set.range e then y v else 0

lemma zx_comp (e : (I ⊕ L) ↪ (N ⊕ L)) (y : (N ⊕ L) → F) : zx e y ∘ e = y ∘ e := by
  classical
  funext j
  simp [zx]

lemma zx_off (e : (I ⊕ L) ↪ (N ⊕ L)) (y : (N ⊕ L) → F) (v : N ⊕ L) (hv : v ∉ Set.range e) :
    zx e y v = 0 := by
  classical
  simp [zx, hv]

lemma zx_char (e : (I ⊕ L) ↪ (N ⊕ L)) (y x : (N ⊕ L) → F) :
    x = zx e y ↔ (x ∘ e = y ∘ e ∧ ∀ v, v ∉ Set.range e → x v = 0) := by
  classical
  constructor
  · rintro rfl
    exact ⟨zx_comp e y, fun v hv => zx_off e y v hv⟩
  · rintro ⟨h1, h2⟩
    funext v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hv
      rw [show zx e y (e j) = y (e j) by simp [zx]]
      exact congrFun h1 j
    · rw [h2 v hv, zx_off e y v hv]

end Absorb2

section Absorb3

variable {N V I : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {L : Type} [Fintype L] [DecidableEq L]

lemma zx_inl (ι : V ↪ N) (e0 : I ↪ V) (y : (N ⊕ L) → F) :
    ((zx ((e0.trans ι).sumMap (Function.Embedding.refl L)) y ∘ Sum.inl) ∘ ι) ∘ e0 =
      ((y ∘ Sum.inl) ∘ ι) ∘ e0 := by
  funext j
  have := congrFun (zx_comp ((e0.trans ι).sumMap (Function.Embedding.refl L)) y) (Sum.inl j)
  simpa [Function.Embedding.coe_sumMap] using this

lemma zx_rc (ι : V ↪ N) (e0 : I ↪ V) (y : (N ⊕ L) → F) :
    rc e0 ((zx ((e0.trans ι).sumMap (Function.Embedding.refl L)) y ∘ Sum.inl) ∘ ι) = 0 := by
  funext s
  apply zx_off
  rw [not_mem_range_e_iff]
  refine ⟨ι s.1, rfl, ?_⟩
  rintro ⟨j, hj⟩
  exact s.2 ⟨j, ι.injective hj⟩

lemma zx_cN (ι : V ↪ N) (e0 : I ↪ V) (y : (N ⊕ L) → F) :
    cN ι (zx ((e0.trans ι).sumMap (Function.Embedding.refl L)) y ∘ Sum.inl) = 0 := by
  funext c
  apply zx_off
  rw [not_mem_range_e_iff]
  refine ⟨c.1, rfl, ?_⟩
  rintro ⟨j, hj⟩
  exact c.2 ⟨e0 j, hj⟩

lemma zx_inr (ι : V ↪ N) (e0 : I ↪ V) (y : (N ⊕ L) → F) :
    zx ((e0.trans ι).sumMap (Function.Embedding.refl L)) y ∘ Sum.inr = y ∘ Sum.inr := by
  funext l
  have := congrFun (zx_comp ((e0.trans ι).sumMap (Function.Embedding.refl L)) y) (Sum.inr l)
  simpa [Function.Embedding.coe_sumMap] using this

lemma Kprop (ι : V ↪ N) (e0 : I ↪ V) (O : SupOp F V V) (α : {v // v ∉ Set.range e0} → Bool)
    (O' : SupOp F I I) (hO : ∀ A B, O (joinOp e0 A B) = joinOp e0 (O' A) (Matrix.trace B • initState α))
    (z z' y y' : (N ⊕ L) → F) :
    liouville (tensorId (liftStep ι true O) L) (z, z') (y, y') =
      if (∀ v, v ∉ Set.range ((e0.trans ι).sumMap (Function.Embedding.refl L)) → y v = y' v)
      then liouville (tensorId (liftStep ι true O) L) (z, z')
        (zx ((e0.trans ι).sumMap (Function.Embedding.refl L)) y,
          zx ((e0.trans ι).sumMap (Function.Embedding.refl L)) y')
      else 0 := by
  classical
  set e := (e0.trans ι).sumMap (Function.Embedding.refl L) with he
  unfold tensorId
  simp only [liouville_supSum, liouville_id', liftStep_eq, if_true, liouville_placeS,
    liouville_initZ]
  simp only [Function.comp_def] at *
  rw [lio_init e0 O α O' hO, lio_init e0 O α O' hO]
  have h1 : (fun x => zx e y (Sum.inl (ι x))) ∘ ⇑e0 = (fun x => y (Sum.inl (ι x))) ∘ ⇑e0 :=
    zx_inl ι e0 y
  have h1' : (fun x => zx e y' (Sum.inl (ι x))) ∘ ⇑e0 = (fun x => y' (Sum.inl (ι x))) ∘ ⇑e0 :=
    zx_inl ι e0 y'
  have h2 : (rc e0 fun x => zx e y (Sum.inl (ι x))) = 0 := zx_rc ι e0 y
  have h2' : (rc e0 fun x => zx e y' (Sum.inl (ι x))) = 0 := zx_rc ι e0 y'
  have h3 : (cN ι fun x => zx e y (Sum.inl x)) = 0 := zx_cN ι e0 y
  have h3' : (cN ι fun x => zx e y' (Sum.inl x)) = 0 := zx_cN ι e0 y'
  have h4 : (fun x => zx e y (Sum.inr x)) = fun x => y (Sum.inr x) := zx_inr ι e0 y
  have h4' : (fun x => zx e y' (Sum.inr x)) = fun x => y' (Sum.inr x) := zx_inr ι e0 y'
  simp only [h1, h1', h2, h2', h4, h4']
  have h3a : (cN ι fun x => zx e y (Sum.inl x)) = cN ι fun x => zx e y' (Sum.inl x) := by
    rw [h3, h3']
  have hoff := offE_iff (L := L) ι e0 y y'
  simp only [Function.comp_def] at hoff
  by_cases hA : rc e0 (fun x => y (Sum.inl (ι x))) = rc e0 (fun x => y' (Sum.inl (ι x)))
  · by_cases hB : cN ι (fun x => y (Sum.inl x)) = cN ι (fun x => y' (Sum.inl x))
    · rw [if_pos (hoff.mpr ⟨hA, hB⟩)]
      simp only [hA, hB, h3a, if_true, one_mul, and_true]
    · rw [if_neg (fun h => hB (hoff.mp h).2)]
      simp only [hB, and_false, if_false, mul_zero, zero_mul]
  · rw [if_neg (fun h => hA (hoff.mp h).1)]
    simp only [hA, if_false, mul_zero, zero_mul]

end Absorb3

section Absorb4

variable {N V I : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {L : Type} [Fintype L] [DecidableEq L]

lemma sum4_swap {α β : Type} [Fintype α] [Fintype β] (T : α → α → β → β → ℂ) :
    ∑ x, ∑ x', ∑ w, ∑ w', T x x' w w' = ∑ w, ∑ w', ∑ x, ∑ x', T x x' w w' := by
  calc ∑ x, ∑ x', ∑ w, ∑ w', T x x' w w' = ∑ x, ∑ w, ∑ x', ∑ w', T x x' w w' :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ w, ∑ x, ∑ x', ∑ w', T x x' w w' := Finset.sum_comm
    _ = ∑ w, ∑ x, ∑ w', ∑ x', T x x' w w' :=
        Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
    _ = ∑ w, ∑ w', ∑ x, ∑ x', T x x' w w' := Finset.sum_congr rfl (fun w _ => Finset.sum_comm)

set_option maxHeartbeats 1000000 in
/-- The first (initializing) step of a lifted well-formed circuit only sees the partial trace onto
its input qudits. -/
lemma absorb (ι : V ↪ N) (e0 : I ↪ V) (O : SupOp F V V) (α : {v // v ∉ Set.range e0} → Bool)
    (O' : SupOp F I I) (hO : ∀ A B, O (joinOp e0 A B) = joinOp e0 (O' A) (Matrix.trace B • initState α))
    (X : Op F (N ⊕ L)) :
    tensorId (liftStep ι true O) L X =
      tensorId (liftStep ι true O) L
        (embedZero ((e0.trans ι).sumMap (Function.Embedding.refl L))
          (ptraceTo ((e0.trans ι).sumMap (Function.Embedding.refl L)) X)) := by
  classical
  set e := (e0.trans ι).sumMap (Function.Embedding.refl L) with he
  set f := tensorId (liftStep ι true O) L with hf
  ext z z'
  rw [sup_apply_eq f X z z', sup_apply_eq f _ z z']
  have hL : ∀ w w' : (N ⊕ L) → F, liouville f (z, z') (w, w') * X w w' =
      if (∀ v, v ∉ Set.range e → w v = w' v) then
        liouville f (z, z') (zx e w, zx e w') * X w w' else 0 := by
    intro w w'
    rw [hf, Kprop ι e0 O α O' hO z z' w w']
    split_ifs <;> first | rfl | simp
  simp only [hL]
  have hR : ∀ x x' : (N ⊕ L) → F, liouville f (z, z') (x, x') *
      embedZero e (ptraceTo e X) x x' =
      ∑ w, ∑ w', if (x = zx e w ∧ x' = zx e w') ∧ (∀ v, v ∉ Set.range e → w v = w' v) then
        liouville f (z, z') (x, x') * X w w' else 0 := by
    intro x x'
    simp only [embedZero, ptraceTo, Matrix.of_apply]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    have hiff : ((w ∘ e = x ∘ e ∧ w' ∘ e = x' ∘ e ∧ ∀ v, v ∉ Set.range e → w v = w' v) ∧
        (∀ v, v ∉ Set.range e → x v = 0 ∧ x' v = 0)) ↔
        ((x = zx e w ∧ x' = zx e w') ∧ (∀ v, v ∉ Set.range e → w v = w' v)) := by
      rw [zx_char e w x, zx_char e w' x']
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨⟨h1.symm, fun v hv => (h4 v hv).1⟩, ⟨h2.symm, fun v hv => (h4 v hv).2⟩⟩, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
        exact ⟨⟨h1.symm, h3.symm, h5⟩, fun v hv => ⟨h2 v hv, h4 v hv⟩⟩
    by_cases hc : (w ∘ e = x ∘ e ∧ w' ∘ e = x' ∘ e ∧ ∀ v, v ∉ Set.range e → w v = w' v)
    · by_cases hz : ∀ v, v ∉ Set.range e → x v = 0 ∧ x' v = 0
      · rw [if_pos hc, if_pos hz, if_pos (hiff.mp ⟨hc, hz⟩)]
        ring
      · rw [if_pos hc, if_neg hz, if_neg (fun h => hz (hiff.mpr h).2)]
        ring
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h).1)]
      ring
  simp only [hR]
  rw [sum4_swap]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
  rw [Finset.sum_eq_single (zx e w)]
  · rw [Finset.sum_eq_single (zx e w')]
    · by_cases hc : ∀ v, v ∉ Set.range e → w v = w' v
      · rw [if_pos hc, if_pos ⟨⟨rfl, rfl⟩, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro x' _ hx'
      rw [if_neg (fun h => hx' h.1.2)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro x' _
    rw [if_neg (fun h => hx h.1.1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Absorb4

section Lists

lemma fse_val {m : ℕ} {T : Fin m → ℕ} (i : Fin m) (s : Fin (T i)) :
    ((finSigmaFinEquiv (⟨i, s⟩ : (j : Fin m) × Fin (T j)) : Fin (∑ j, T j)) : ℕ) =
      (∑ l : Fin i, T (Fin.castLE i.2.le l)) + s :=
  finSigmaFinEquiv_apply _

lemma psum_eq {m : ℕ} (T : Fin m → ℕ) (i : ℕ) (hi : i ≤ m) :
    (∑ l : Fin i, T (Fin.castLE hi l)) = ∑ l ∈ Finset.range i, (if h : l < m then T ⟨l, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => if h : l < m then T ⟨l, h⟩ else 0) i]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [dif_pos (lt_of_lt_of_le l.2 hi)]
  rfl

lemma psum_mono {m : ℕ} (T : Fin m → ℕ) (i i' : Fin m) (h : i < i') :
    (∑ l : Fin i, T (Fin.castLE i.2.le l)) + T i ≤ ∑ l : Fin i', T (Fin.castLE i'.2.le l) := by
  rw [psum_eq T i i.2.le, psum_eq T i' i'.2.le]
  have hT : T i = (if h : (i : ℕ) < m then T ⟨i, h⟩ else 0) := by
    rw [dif_pos i.2]
  rw [hT, ← Finset.sum_range_succ]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_range] at hx ⊢
  have : (i : ℕ) < i' := h
  omega

lemma finRange_sigma {m : ℕ} (T : Fin m → ℕ) :
    List.finRange (∑ i, T i) = (List.finRange m).flatMap
      (fun i => (List.finRange (T i)).map
        (fun s => finSigmaFinEquiv (⟨i, s⟩ : (j : Fin m) × Fin (T j)))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_finRange _)
  · rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp (fun {s s'} hss => ?_)
      rw [Fin.lt_iff_val_lt_val, fse_val, fse_val]
      have : (s : ℕ) < s' := hss
      omega
    · refine (List.pairwise_lt_finRange _).imp (fun {i i'} hii => ?_)
      intro x hx y hy
      rw [List.mem_map] at hx hy
      obtain ⟨s, -, rfl⟩ := hx
      obtain ⟨s', -, rfl⟩ := hy
      rw [Fin.lt_iff_val_lt_val, fse_val, fse_val]
      have h1 := psum_mono T i i' hii
      have h2 : (s : ℕ) < T i := s.2
      omega
  · intro t
    simp only [List.mem_finRange, true_iff, List.mem_flatMap, List.mem_map]
    refine ⟨(finSigmaFinEquiv.symm t).1, trivial, (finSigmaFinEquiv.symm t).2,
      trivial, ?_⟩
    exact Equiv.apply_symm_apply finSigmaFinEquiv t

end Lists

section Seq

variable {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
  {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ} {L : Type} [Fintype L] [DecidableEq L]

lemma seq_step (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (ζ : (Σ i, M i) → ℂ) (p : (j : Fin (n + 1)) × Fin (T j)) :
    (seqComp ι Q).step (finSigmaFinEquiv p) ζ =
      ((Q p.1).lift (ι p.1)).step p.2 (fun j => ζ ⟨p.1, j⟩) := by
  show (let q := finSigmaFinEquiv.symm (finSigmaFinEquiv p)
    ((Q q.1).lift (ι q.1)).step q.2 (fun j => ζ ⟨q.1, j⟩)) = _
  generalize hq : finSigmaFinEquiv.symm (finSigmaFinEquiv p) = q
  have : q = p := by rw [← hq]; simp
  subst this
  rfl

/-- The fold of stage `i` of the composite. -/
noncomputable def SF (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Fa : Fin (∑ i, T i) → SupOp F N N) (ζ : (Σ i, M i) → ℂ) (i : Fin (n + 1))
    (Y : Op F (N ⊕ L)) : Op F (N ⊕ L) :=
  foldR ((Q i).lift (ι i)) (fun j => ζ ⟨i, j⟩) (fun s => Fa (finSigmaFinEquiv ⟨i, s⟩))
    (List.finRange (T i)) Y

lemma seq_fold (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Fa : Fin (∑ i, T i) → SupOp F N N) (ζ : (Σ i, M i) → ℂ) (X0 : Op F (N ⊕ L)) :
    (List.finRange (∑ i, T i)).foldl
      (fun X t => tensorId (Fa t) L (tensorId ((seqComp ι Q).step t ζ) L X)) X0 =
    (List.finRange (n + 1)).foldl (fun Y i => SF ι Q Fa ζ i Y) X0 := by
  rw [finRange_sigma, List.foldl_flatMap]
  refine congrArg (fun g => List.foldl g X0 (List.finRange (n + 1))) ?_
  funext Y i
  rw [List.foldl_map]
  unfold SF foldR stepF
  refine congrArg (fun g => List.foldl g Y (List.finRange (T i))) ?_
  funext Z s
  rw [seq_step ι Q ζ ⟨i, s⟩]

lemma finRange_cons (k : ℕ) (h : 0 < k) : ∃ rest, List.finRange k = ⟨0, h⟩ :: rest := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact ⟨_, List.finRange_succ⟩

lemma SF_absorb (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Fa : Fin (∑ i, T i) → SupOp F N N) (ζ : (Σ i, M i) → ℂ) (i : Fin (n + 1))
    (hW : (Q i).IsWellFormed) (Y : Op F (N ⊕ L)) :
    SF ι Q Fa ζ i Y = SF ι Q Fa ζ i
      (embedZero (((Q i).inE.trans (ι i)).sumMap (Function.Embedding.refl L))
        (ptraceTo (((Q i).inE.trans (ι i)).sumMap (Function.Embedding.refl L)) Y)) := by
  obtain ⟨h0, hinit⟩ := hW
  obtain ⟨α, O', hO⟩ := hinit (fun j => ζ ⟨i, j⟩)
  obtain ⟨rest, hrest⟩ := finRange_cons (T i) h0
  have hstep : ((Q i).lift (ι i)).step ⟨0, h0⟩ (fun j => ζ ⟨i, j⟩) =
      liftStep (ι i) true ((Q i).step ⟨0, h0⟩ (fun j => ζ ⟨i, j⟩)) := rfl
  have key : tensorId (((Q i).lift (ι i)).step ⟨0, h0⟩ (fun j => ζ ⟨i, j⟩)) L Y =
      tensorId (((Q i).lift (ι i)).step ⟨0, h0⟩ (fun j => ζ ⟨i, j⟩)) L
        (embedZero (((Q i).inE.trans (ι i)).sumMap (Function.Embedding.refl L))
          (ptraceTo (((Q i).inE.trans (ι i)).sumMap (Function.Embedding.refl L)) Y)) := by
    rw [hstep]
    exact absorb (ι i) (Q i).inE _ α O' hO Y
  unfold SF foldR
  rw [hrest, List.foldl_cons, List.foldl_cons]
  unfold stepF
  rw [key]

end Seq

section Seq2

variable {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
  {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- The state after the stages `0, …, k`, each stage run as a lifted circuit. -/
noncomputable def st (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Fa : Fin (∑ i, T i) → SupOp F N N) (ζ : (Σ i, M i) → ℂ) (σ : Op F (B 0 ⊕ L)) :
    (k : ℕ) → (hk : k < n + 1) → Op F (B (k + 1) ⊕ L)
  | 0, h => ((Q ⟨0, h⟩).lift (ι ⟨0, h⟩)).corruptedRun
      (fun s => Fa (finSigmaFinEquiv ⟨⟨0, h⟩, s⟩)) (fun j => ζ ⟨⟨0, h⟩, j⟩) L σ
  | k + 1, h => ((Q ⟨k + 1, h⟩).lift (ι ⟨k + 1, h⟩)).corruptedRun
      (fun s => Fa (finSigmaFinEquiv ⟨⟨k + 1, h⟩, s⟩)) (fun j => ζ ⟨⟨k + 1, h⟩, j⟩) L
      (st ι Q Fa ζ σ k (Nat.lt_of_succ_lt h))

lemma take_finRange_succ (k : ℕ) (h : k + 1 < n + 1) :
    (List.finRange (n + 1)).take (k + 1 + 1) =
      (List.finRange (n + 1)).take (k + 1) ++ [(⟨k + 1, h⟩ : Fin (n + 1))] := by
  rw [List.take_succ]
  congr 1
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
  rfl

lemma st_eq (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (hW : ∀ i, (Q i).IsWellFormed)
    (hN : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Q i).outE.trans (ι i) = (Q ⟨i.val + 1, h⟩).inE.trans (ι ⟨i.val + 1, h⟩))
    (Fa : Fin (∑ i, T i) → SupOp F N N) (ζ : (Σ i, M i) → ℂ) (σ : Op F (B 0 ⊕ L)) :
    ∀ (k : ℕ) (hk : k < n + 1),
      ptraceTo (((Q ⟨k, hk⟩).outE.trans (ι ⟨k, hk⟩)).sumMap (Function.Embedding.refl L))
        (((List.finRange (n + 1)).take (k + 1)).foldl (fun Y i => SF ι Q Fa ζ i Y)
          (embedZero (((Q ⟨0, Nat.succ_pos n⟩).inE.trans (ι ⟨0, Nat.succ_pos n⟩)).sumMap
            (Function.Embedding.refl L)) σ)) = st ι Q Fa ζ σ k hk := by
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨rest, hrest⟩ := finRange_cons (n + 1) (Nat.succ_pos n)
    rw [hrest]
    rfl
  | succ k ih =>
    intro hk
    rw [take_finRange_succ k hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [SF_absorb ι Q Fa ζ ⟨k + 1, hk⟩ (hW _)]
    have e1 : ptraceTo (((Q ⟨k + 1, hk⟩).inE.trans (ι ⟨k + 1, hk⟩)).sumMap
        (Function.Embedding.refl L))
        (((List.finRange (n + 1)).take (k + 1)).foldl (fun Y i => SF ι Q Fa ζ i Y)
          (embedZero (((Q ⟨0, Nat.succ_pos n⟩).inE.trans (ι ⟨0, Nat.succ_pos n⟩)).sumMap
            (Function.Embedding.refl L)) σ)) = st ι Q Fa ζ σ k (Nat.lt_of_succ_lt hk) := by
      rw [← hN ⟨k, Nat.lt_of_succ_lt hk⟩ hk]
      exact ih (Nat.lt_of_succ_lt hk)
    rw [e1]
    rfl

lemma seq_run (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (hW : ∀ i, (Q i).IsWellFormed)
    (hN : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Q i).outE.trans (ι i) = (Q ⟨i.val + 1, h⟩).inE.trans (ι ⟨i.val + 1, h⟩))
    (Fa : Fin (∑ i, T i) → SupOp F N N) (ζ : (Σ i, M i) → ℂ) (σ : Op F (B 0 ⊕ L)) :
    (seqComp ι Q).corruptedRun Fa ζ L σ = st ι Q Fa ζ σ n (Nat.lt_succ_self n) := by
  rw [← st_eq ι Q hW hN Fa ζ σ n (Nat.lt_succ_self n)]
  unfold Circuit.corruptedRun
  rw [seq_fold, List.take_of_length_le (by simp)]
  rfl

end Seq2

section DevTools

variable {N' I O M' : Type} {T' : ℕ} [Fintype N'] [DecidableEq N'] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] {L : Type} [Fintype L] [DecidableEq L]

lemma embedZero_add {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ↪ Y) (σ₁ σ₂ : Op F X) :
    embedZero e (σ₁ + σ₂) = embedZero e σ₁ + embedZero e σ₂ := by
  ext y y'
  simp only [embedZero, Matrix.of_apply, Matrix.add_apply, add_mul]

lemma embedZero_smul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ↪ Y) (c : ℂ) (σ : Op F X) :
    embedZero e (c • σ) = c • embedZero e σ := by
  ext y y'
  simp only [embedZero, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The corrupted run as a linear map of the input. -/
noncomputable def runLin (Q' : Circuit F N' I O M' T') (Fa : Fin T' → SupOp F N' N') (ζ : M' → ℂ) :
    Op F (I ⊕ L) →ₗ[ℂ] Op F (O ⊕ L) where
  toFun σ := Q'.corruptedRun Fa ζ L σ
  map_add' σ₁ σ₂ := by
    rw [run_eq, run_eq, run_eq, embedZero_add, foldR_add, ptraceTo_add]
  map_smul' c σ := by
    rw [run_eq, run_eq, embedZero_smul, foldR_smul, ptraceTo_smul]
    rfl

lemma runLin_apply (Q' : Circuit F N' I O M' T') (Fa : Fin T' → SupOp F N' N') (ζ : M' → ℂ)
    (σ : Op F (I ⊕ L)) : runLin (L := L) Q' Fa ζ σ = Q'.corruptedRun Fa ζ L σ := rfl

lemma isDev_mono {Y : Type} [Fintype Y] [DecidableEq Y] {E E' : Set (Finset Y)}
    {S S' : Set (Op F Y)} (hE : E' ⊆ E) (hS : S ⊆ S') {σ : Op F Y} (h : IsDev E S σ) :
    IsDev E' S' σ := by
  unfold IsDev at h ⊢
  refine Submodule.span_mono ?_ h
  rintro τ ⟨τ0, hτ0, P, hP, hav, c, rfl⟩
  exact ⟨τ0, hS hτ0, P, hP, fun e he => hav e (hE he), c, rfl⟩

lemma extBad_mono {Y : Type} {E E' : Set (Finset Y)} (h : E' ⊆ E) (L : Type) :
    extBad E' L ⊆ extBad E L := by
  unfold extBad badSum
  intro e he
  rcases he with ⟨e0, he0, rfl⟩ | he
  · exact Or.inl ⟨e0, h he0, rfl⟩
  · exact Or.inr he

/-- Linear maps sending each Pauli deviation into `W` send every deviation into `W`. -/
lemma isDev_induct {Y Z : Type} [Fintype Y] [DecidableEq Y] {E : Set (Finset Y)} {S : Set (Op F Y)}
    (R : Op F Y →ₗ[ℂ] Op F Z) (W : Submodule ℂ (Op F Z))
    (hR : ∀ τ0 ∈ S, ∀ P : SupOp F Y Y, IsPauliSup P → IsAvoiding E (supSupp P) → R (P τ0) ∈ W)
    {σ : Op F Y} (h : IsDev E S σ) : R σ ∈ W := by
  unfold IsDev at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ0, hτ0, P, hP, hav, c, rfl⟩ := hx
    rw [map_smul]
    exact W.smul_mem c (hR τ0 hτ0 P hP hav)
  | zero => rw [map_zero]; exact W.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx

lemma pauli_isDev {Y : Type} [Fintype Y] [DecidableEq Y] {E : Set (Finset Y)} {τ0 : Op F Y}
    (P : SupOp F Y Y) (hP : IsPauliSup P) (hav : IsAvoiding E (supSupp P)) :
    IsDev E {τ0} (P τ0) := by
  apply Submodule.subset_span
  exact ⟨τ0, rfl, P, hP, hav, 1, by rw [one_smul]⟩

end DevTools

section CodeTools

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] {L : Type} [Fintype L] [DecidableEq L]

lemma isometry_same (D D' : EncodedCode F V K K') (h : D.Same D') : D.isometry = D'.isometry := by
  classical
  obtain ⟨hX, hZ, he⟩ := h
  have hstab : D.stab = D'.stab := by
    unfold EncodedCode.stab
    rw [hX, hZ]
  have hiff : ∀ v x, v - D.enc x ∈ D.stab ↔ v - D'.enc x ∈ D.stab := by
    intro v x
    have h1 := he x
    constructor
    · intro h2
      have := D.stab.add_mem h2 h1
      rwa [sub_add_sub_cancel] at this
    · intro h2
      have := D.stab.sub_mem h2 h1
      rwa [sub_sub_sub_cancel_right] at this
  ext v x
  unfold EncodedCode.isometry
  simp only [Matrix.of_apply]
  by_cases hv : v - D.enc x ∈ D.stab
  · rw [if_pos hv, if_pos (hstab ▸ (hiff v x).mp hv), hstab]
  · rw [if_neg hv, if_neg (fun h => hv ((hiff v x).mpr (hstab ▸ h)))]

lemma encodeExt_same (D D' : DecoratedCode F V K K') (h : D.toEncodedCode.Same D'.toEncodedCode)
    (ρ : Op F (K ⊕ L)) (γ : Op F K') : D.encodeExt L ρ γ = D'.encodeExt L ρ γ := by
  unfold DecoratedCode.encodeExt
  rw [isometry_same _ _ h]

lemma encSet_same (D D' : DecoratedCode F V K K') (h : D.toEncodedCode.Same D'.toEncodedCode)
    (hΓ : D.Γ ⊆ D'.Γ) (S : Set (Op F (K ⊕ L))) : D.encSet L S ⊆ D'.encSet L S := by
  rintro τ ⟨ρ0, hρ0, γ, hγ, rfl⟩
  exact ⟨ρ0, hρ0, γ, hΓ hγ, encodeExt_same D D' h ρ0 γ⟩

lemma encSet_mono (D : DecoratedCode F V K K') {S S' : Set (Op F (K ⊕ L))} (h : S ⊆ S') :
    D.encSet L S ⊆ D.encSet L S' := by
  rintro τ ⟨ρ0, hρ0, γ, hγ, rfl⟩
  exact ⟨ρ0, h hρ0, γ, hγ, rfl⟩

end CodeTools

section CompTools

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {L : Type} [Fintype L] [DecidableEq L]

lemma liouville_comp (P : SupOp F X Y) (R : SupOp F Y Z) (zz xx) :
    liouville (R ∘ₗ P) zz xx = ∑ w, ∑ w', liouville R zz (w, w') * liouville P (w, w') xx := by
  show (R (P (Matrix.single xx.1 xx.2 1))) zz.1 zz.2 = _
  rw [sup_apply_eq R]
  rfl

lemma tensorId_apply2 (G : SupOp F X Y) (W : Op F (X ⊕ L)) (y y' : (Y ⊕ L) → F) :
    tensorId G L W y y' = ∑ x, ∑ x', liouville G (y ∘ Sum.inl, y' ∘ Sum.inl)
      (x ∘ Sum.inl, x' ∘ Sum.inl) *
        (if x ∘ Sum.inr = y ∘ Sum.inr ∧ x' ∘ Sum.inr = y' ∘ Sum.inr then 1 else 0) * W x x' := by
  show (∑ x, ∑ x', liouville G (y ∘ Sum.inl, y' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
      liouville (LinearMap.id : SupOp F L L) (y ∘ Sum.inr, y' ∘ Sum.inr)
        (x ∘ Sum.inr, x' ∘ Sum.inr) * W x x') = _
  simp only [liouville_id']

lemma sum_fix_inr (c : L → F) (g : ((Y ⊕ L) → F) → ℂ) :
    ∑ u : (Y ⊕ L) → F, (if u ∘ Sum.inr = c then g u else 0) = ∑ w, g (Sum.elim w c) := by
  rw [sum_sumArrow]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_eq_single c]
  · rw [if_pos (Sum.elim_comp_inr w c)]
  · intro b _ hb
    rw [if_neg (by rw [Sum.elim_comp_inr]; exact hb)]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma tensorId_comp (P : SupOp F X Y) (R : SupOp F Y Z) (W : Op F (X ⊕ L)) :
    tensorId (R ∘ₗ P) L W = tensorId R L (tensorId P L W) := by
  ext z z'
  rw [tensorId_apply2, tensorId_apply2]
  simp only [tensorId_apply2]
  -- right side: fix the external part of the intermediate variables
  have hRHS : ∀ u u' : (Y ⊕ L) → F,
      liouville R (z ∘ Sum.inl, z' ∘ Sum.inl) (u ∘ Sum.inl, u' ∘ Sum.inl) *
        (if u ∘ Sum.inr = z ∘ Sum.inr ∧ u' ∘ Sum.inr = z' ∘ Sum.inr then 1 else 0) *
        (∑ x, ∑ x', liouville P (u ∘ Sum.inl, u' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
          (if x ∘ Sum.inr = u ∘ Sum.inr ∧ x' ∘ Sum.inr = u' ∘ Sum.inr then 1 else 0) * W x x') =
      if u ∘ Sum.inr = z ∘ Sum.inr then (if u' ∘ Sum.inr = z' ∘ Sum.inr then
        liouville R (z ∘ Sum.inl, z' ∘ Sum.inl) (u ∘ Sum.inl, u' ∘ Sum.inl) *
        (∑ x, ∑ x', liouville P (u ∘ Sum.inl, u' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
          (if x ∘ Sum.inr = z ∘ Sum.inr ∧ x' ∘ Sum.inr = z' ∘ Sum.inr then 1 else 0) * W x x')
        else 0) else 0 := by
    intro u u'
    by_cases h1 : u ∘ Sum.inr = z ∘ Sum.inr
    · by_cases h2 : u' ∘ Sum.inr = z' ∘ Sum.inr
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one, h1, h2]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero, zero_mul]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero, zero_mul]
  simp only [hRHS]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_fix_inr]
  have hin : ∀ w, (∑ u' : (Y ⊕ L) → F, if u' ∘ Sum.inr = z' ∘ Sum.inr then
      liouville R (z ∘ Sum.inl, z' ∘ Sum.inl) ((Sum.elim w (z ∘ Sum.inr)) ∘ Sum.inl, u' ∘ Sum.inl) *
        (∑ x, ∑ x', liouville P ((Sum.elim w (z ∘ Sum.inr)) ∘ Sum.inl, u' ∘ Sum.inl)
          (x ∘ Sum.inl, x' ∘ Sum.inl) *
          (if x ∘ Sum.inr = z ∘ Sum.inr ∧ x' ∘ Sum.inr = z' ∘ Sum.inr then 1 else 0) * W x x')
      else 0) = ∑ w', liouville R (z ∘ Sum.inl, z' ∘ Sum.inl) (w, w') *
        (∑ x, ∑ x', liouville P (w, w') (x ∘ Sum.inl, x' ∘ Sum.inl) *
          (if x ∘ Sum.inr = z ∘ Sum.inr ∧ x' ∘ Sum.inr = z' ∘ Sum.inr then 1 else 0) * W x x') := by
    intro w
    rw [sum_fix_inr]
    simp only [Sum.elim_comp_inl]
  simp only [Sum.elim_comp_inl] at hin
  simp only [Sum.elim_comp_inl, hin]
  simp only [liouville_comp, Finset.sum_mul, Finset.mul_sum]
  rw [sum4_swap]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ =>
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))))
  ring

end CompTools

section StageFT

variable {N V I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {K0 Kin Kout K'in K'out : Type} [Fintype K0] [DecidableEq K0] [Fintype Kin] [DecidableEq Kin]
  [Fintype Kout] [DecidableEq Kout] [Fintype K'in] [DecidableEq K'in] [Fintype K'out]
  [DecidableEq K'out]

lemma lift_FT_gen (Q : Circuit F V I O M T) (ι : V ↪ N) (Erun : Set (Finset (V × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (SupOp F Kin Kout)) (hG : IsFTGadget Q Erun Din Dout Ob) (ℓ : ℕ)
    (ρ : Op F (K0 ⊕ Fin ℓ)) (C : Set (SupOp F K0 Kin)) (X : Op F (I ⊕ Fin ℓ))
    (hX : IsDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) (logicalImage C (Fin ℓ) ρ)) X)
    (G : Fin T → SupOp F N N) (hGP : ∀ t, IsPauliSup (G t))
    (hav : ∀ e ∈ Erun, ¬ (e.image (fun p => (ι p.1, p.2)) ⊆ faultSupp G)) (ζ : M → ℂ) :
    IsDev (extBad Dout.E (Fin ℓ))
      (Dout.encSet (Fin ℓ) (logicalImage {O | ∃ P ∈ C, ∃ R ∈ Ob, O = R ∘ₗ P} (Fin ℓ) ρ))
      ((Q.lift ι).corruptedRun G ζ (Fin ℓ) X) := by
  rw [← runLin_apply]
  refine isDev_induct (runLin (Q.lift ι) G ζ) _ ?_ hX
  intro τ0 hτ0 P hP hav'
  obtain ⟨ρk, ⟨P0, hP0, rfl⟩, γ, hγ, rfl⟩ := hτ0
  rw [runLin_apply]
  have hdev : IsDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {tensorId P0 (Fin ℓ) ρ})
      (P (Din.encodeExt (Fin ℓ) (tensorId P0 (Fin ℓ) ρ) γ)) := by
    refine isDev_mono (le_refl _) ?_ (pauli_isDev P hP hav')
    rintro τ rfl
    exact ⟨_, rfl, γ, hγ, rfl⟩
  have hsub : Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) (tensorId P0 (Fin ℓ) ρ)) ⊆
      Dout.encSet (Fin ℓ) (logicalImage {O | ∃ P ∈ C, ∃ R ∈ Ob, O = R ∘ₗ P} (Fin ℓ) ρ) := by
    apply encSet_mono
    rintro τ ⟨R, hR, rfl⟩
    exact ⟨R ∘ₗ P0, ⟨P0, hP0, R, hR, rfl⟩, (tensorId_comp P0 R ρ).symm⟩
  refine (Submodule.span_mono ?_) (liftGen Q ι Erun _ ζ
    (Submodule.span ℂ {τ | IsPauliDev (extBad Dout.E (Fin ℓ))
      (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) (tensorId P0 (Fin ℓ) ρ))) τ})
    (fun G' hG' => hG.2.2.2 ℓ _ _ hdev G' hG' ζ) G (fun _ => 1) (fun _ _ => 1) (fun t _ => G t)
    (fun t _ => hGP t) (fun t => by simp) (fun idx => hav))
  rintro τ ⟨τ1, hτ1, P', hP', hav1, c, rfl⟩
  exact ⟨τ1, hsub hτ1, P', hP', hav1, c, rfl⟩

end StageFT

section SeqFT

variable {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
  {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B K K' : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] [∀ j, Fintype (K' j)] [∀ j, DecidableEq (K' j)]
  {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ}

lemma stage_avoid (ι : ∀ i, V i ↪ N) (Erun : ∀ i : Fin (n + 1), Set (Finset (V i × Fin (T i))))
    (G : Fin (∑ i, T i) → SupOp F N N) (hav : IsAvoiding (seqBad ι Erun) (faultSupp G))
    (i : Fin (n + 1)) :
    ∀ e ∈ Erun i, ¬ (e.image (fun p => (ι i p.1, p.2)) ⊆
      faultSupp (fun s => G (finSigmaFinEquiv ⟨i, s⟩))) := by
  classical
  intro e he hsub
  apply hav (e.image fun p => (ι i p.1, finSigmaFinEquiv ⟨i, p.2⟩))
  · exact Set.mem_iUnion.mpr ⟨i, e, he, rfl⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have h1 := hsub (Finset.mem_image_of_mem (fun p => (ι i p.1, p.2)) hp)
    simp only [faultSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    exact h1

lemma seq_dev (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Erun : ∀ i : Fin (n + 1), Set (Finset (V i × Fin (T i))))
    (Din : ∀ i : Fin (n + 1), DecoratedCode F (B i) (K i) (K' i))
    (Dout : ∀ i : Fin (n + 1), DecoratedCode F (B (i + 1)) (K (i + 1)) (K' (i + 1)))
    (Ob : ∀ i : Fin (n + 1), Set (SupOp F (K i) (K (i + 1))))
    (hG : ∀ i, IsFTGadget (Q i) (Erun i) (Din i) (Dout i) (Ob i))
    (hC : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Dout i).toEncodedCode.Same (Din ⟨i.val + 1, h⟩).toEncodedCode)
    (hΓ : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Dout i).Γ ⊆ (Din ⟨i.val + 1, h⟩).Γ)
    (hE : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Din ⟨i.val + 1, h⟩).E ⊆ (Dout i).E)
    (G : Fin (∑ i, T i) → SupOp F N N) (hGP : ∀ t, IsPauliSup (G t))
    (hav : IsAvoiding (seqBad ι Erun) (faultSupp G)) (ζ : (Σ i, M i) → ℂ) (ℓ : ℕ)
    (ρ : Op F (K 0 ⊕ Fin ℓ)) (σ : Op F (B 0 ⊕ Fin ℓ))
    (hσ : IsDev (extBad (Din ⟨0, Nat.succ_pos n⟩).E (Fin ℓ))
      ((Din ⟨0, Nat.succ_pos n⟩).encSet (Fin ℓ) {ρ}) σ) :
    ∀ (k : ℕ) (hk : k < n + 1), IsDev (extBad (Dout ⟨k, hk⟩).E (Fin ℓ))
      ((Dout ⟨k, hk⟩).encSet (Fin ℓ) (logicalImage
        (chainComp k (fun i : Fin (k + 1) => Ob (Fin.castLE (Nat.succ_le_of_lt hk) i))) (Fin ℓ) ρ))
      (st ι Q G ζ σ k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    show IsDev _ _ (((Q ⟨0, hk⟩).lift (ι ⟨0, hk⟩)).corruptedRun
      (fun s => G (finSigmaFinEquiv ⟨⟨0, hk⟩, s⟩)) (fun j => ζ ⟨⟨0, hk⟩, j⟩) (Fin ℓ) σ)
    exact liftGen (Q ⟨0, hk⟩) (ι ⟨0, hk⟩) (Erun ⟨0, hk⟩) σ _ _
      (fun G' hG' => (hG ⟨0, hk⟩).2.2.2 ℓ ρ σ hσ G' hG' _) _ (fun _ => 1) (fun _ _ => 1)
      (fun s _ => G (finSigmaFinEquiv ⟨⟨0, hk⟩, s⟩)) (fun s _ => hGP _) (fun s => by simp)
      (fun idx => stage_avoid ι Erun G hav ⟨0, hk⟩)
  | succ k ih =>
    intro hk
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    have hX := isDev_mono (extBad_mono (hE ⟨k, hk'⟩ hk) (Fin ℓ))
      (encSet_same _ _ (hC ⟨k, hk'⟩ hk) (hΓ ⟨k, hk'⟩ hk) _) (ih hk')
    show IsDev _ _ (((Q ⟨k + 1, hk⟩).lift (ι ⟨k + 1, hk⟩)).corruptedRun
      (fun s => G (finSigmaFinEquiv ⟨⟨k + 1, hk⟩, s⟩)) (fun j => ζ ⟨⟨k + 1, hk⟩, j⟩) (Fin ℓ)
      (st ι Q G ζ σ k hk'))
    exact lift_FT_gen (Q ⟨k + 1, hk⟩) (ι ⟨k + 1, hk⟩) (Erun ⟨k + 1, hk⟩) _ _ _ (hG ⟨k + 1, hk⟩) ℓ ρ
      _ _ hX _ (fun s => hGP _) (stage_avoid ι Erun G hav ⟨k + 1, hk⟩) _

end SeqFT

section Mend

variable {Y K0 : Type} [Fintype Y] [DecidableEq Y]

/-- Sums of elements of submodules indexed by superoperators. -/
def mendSub (f : SupOp F K0 K0 → Submodule ℂ (Op F Y)) : Submodule ℂ (Op F Y) where
  carrier := {X | ∃ (r : ℕ) (σs : Fin r → Op F Y) (Ls : Fin r → SupOp F K0 K0),
    X = ∑ j, σs j ∧ ∀ j, σs j ∈ f (Ls j)}
  add_mem' := by
    rintro X Y' ⟨r1, σs1, Ls1, h1, hd1⟩ ⟨r2, σs2, Ls2, h2, hd2⟩
    refine ⟨r1 + r2, Fin.append σs1 σs2, Fin.append Ls1 Ls2, ?_, fun j => ?_⟩
    · rw [Fin.sum_univ_add, h1, h2]
      simp [Fin.append_left, Fin.append_right]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left, Fin.append_left]
        exact hd1 i
      · rw [Fin.append_right, Fin.append_right]
        exact hd2 i
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp, fun j => j.elim0⟩
  smul_mem' := by
    rintro c X ⟨r, σs, Ls, h, hd⟩
    exact ⟨r, fun j => c • σs j, Ls, by rw [h, Finset.smul_sum],
      fun j => Submodule.smul_mem _ c (hd j)⟩

lemma mendSub_map {Z : Type} [Fintype Z] [DecidableEq Z] (f : SupOp F K0 K0 → Submodule ℂ (Op F Y))
    (g : SupOp F K0 K0 → Submodule ℂ (Op F Z)) (R : Op F Y →ₗ[ℂ] Op F Z)
    (hR : ∀ L X, X ∈ f L → R X ∈ g L) {X : Op F Y} (hX : X ∈ mendSub f) : R X ∈ mendSub g := by
  obtain ⟨r, σs, Ls, rfl, hd⟩ := hX
  exact ⟨r, fun j => R (σs j), Ls, map_sum R _ _, fun j => hR _ _ (hd j)⟩

end Mend

section SeqMend

variable {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
  {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B K K' : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] [∀ j, Fintype (K' j)] [∀ j, DecidableEq (K' j)]
  {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ}

lemma seq_mend (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Erun : ∀ i : Fin (n + 1), Set (Finset (V i × Fin (T i))))
    (Din : ∀ i : Fin (n + 1), DecoratedCode F (B i) (K i) (K' i))
    (Dout : ∀ i : Fin (n + 1), DecoratedCode F (B (i + 1)) (K (i + 1)) (K' (i + 1)))
    (Ob : ∀ i : Fin (n + 1), Set (SupOp F (K i) (K (i + 1))))
    (hG : ∀ i, IsFTGadget (Q i) (Erun i) (Din i) (Dout i) (Ob i))
    (hM : IsMending (Q ⟨0, Nat.succ_pos n⟩) (Erun ⟨0, Nat.succ_pos n⟩) (Din ⟨0, Nat.succ_pos n⟩)
      (Dout ⟨0, Nat.succ_pos n⟩) (Ob ⟨0, Nat.succ_pos n⟩))
    (hC : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Dout i).toEncodedCode.Same (Din ⟨i.val + 1, h⟩).toEncodedCode)
    (hΓ : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Dout i).Γ ⊆ (Din ⟨i.val + 1, h⟩).Γ)
    (hE : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Din ⟨i.val + 1, h⟩).E ⊆ (Dout i).E)
    (G : Fin (∑ i, T i) → SupOp F N N) (hGP : ∀ t, IsPauliSup (G t))
    (hav : IsAvoiding (seqBad ι Erun) (faultSupp G)) (ζ : (Σ i, M i) → ℂ) (ℓ : ℕ)
    (ρ : Op F (K 0 ⊕ Fin ℓ)) (σ : Op F (B 0 ⊕ Fin ℓ))
    (hσ : IsDev (extBad (∅ : Set (Finset (B 0))) (Fin ℓ))
      ((Din ⟨0, Nat.succ_pos n⟩).encSet (Fin ℓ) {ρ}) σ) :
    ∀ (k : ℕ) (hk : k < n + 1), st ι Q G ζ σ k hk ∈ mendSub (fun Lg => Submodule.span ℂ
      {τ | IsPauliDev (extBad (Dout ⟨k, hk⟩).E (Fin ℓ))
        ((Dout ⟨k, hk⟩).encSet (Fin ℓ) (logicalImage (compRight
          (chainComp k (fun i : Fin (k + 1) => Ob (Fin.castLE (Nat.succ_le_of_lt hk) i))) Lg)
          (Fin ℓ) ρ)) τ}) := by
  intro k
  induction k with
  | zero =>
    intro hk
    show (((Q ⟨0, hk⟩).lift (ι ⟨0, hk⟩)).corruptedRun
      (fun s => G (finSigmaFinEquiv ⟨⟨0, hk⟩, s⟩)) (fun j => ζ ⟨⟨0, hk⟩, j⟩) (Fin ℓ) σ) ∈ _
    exact liftGen (Q ⟨0, hk⟩) (ι ⟨0, hk⟩) (Erun ⟨0, hk⟩) σ _ _
      (fun G' hG' => hM.2 ℓ ρ σ hσ G' hG' _) _ (fun _ => 1) (fun _ _ => 1)
      (fun s _ => G (finSigmaFinEquiv ⟨⟨0, hk⟩, s⟩)) (fun s _ => hGP _) (fun s => by simp)
      (fun idx => stage_avoid ι Erun G hav ⟨0, hk⟩)
  | succ k ih =>
    intro hk
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    show (runLin ((Q ⟨k + 1, hk⟩).lift (ι ⟨k + 1, hk⟩))
      (fun s => G (finSigmaFinEquiv ⟨⟨k + 1, hk⟩, s⟩)) (fun j => ζ ⟨⟨k + 1, hk⟩, j⟩)
      (st ι Q G ζ σ k hk')) ∈ _
    refine mendSub_map _ _ _ ?_ (ih hk')
    intro Lg X hX
    have hX' := isDev_mono (extBad_mono (hE ⟨k, hk'⟩ hk) (Fin ℓ))
      (encSet_same _ _ (hC ⟨k, hk'⟩ hk) (hΓ ⟨k, hk'⟩ hk) _) hX
    have h1 := lift_FT_gen (Q ⟨k + 1, hk⟩) (ι ⟨k + 1, hk⟩) (Erun ⟨k + 1, hk⟩) _ _ _ (hG ⟨k + 1, hk⟩) ℓ
      ρ _ _ hX' _ (fun s => hGP _) (stage_avoid ι Erun G hav ⟨k + 1, hk⟩)
      (fun j => ζ ⟨⟨k + 1, hk⟩, j⟩)
    rw [runLin_apply]
    refine isDev_mono (le_refl _) (encSet_mono _ ?_) h1
    rintro τ ⟨O, ⟨P, ⟨P0, hP0, rfl⟩, R, hR, rfl⟩, rfl⟩
    exact ⟨R ∘ₗ P0 ∘ₗ Lg, ⟨R ∘ₗ P0, ⟨P0, hP0, R, hR, rfl⟩, rfl⟩, rfl⟩

end SeqMend

section WF0

variable {N V I : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

lemma sum_glue {M0 : Type} [AddCommMonoid M0] {W : Type} [Fintype W] [DecidableEq W] (κ : W ↪ N)
    (f : (N → F) → M0) : ∑ x, f x = ∑ u, ∑ c, f (glueN κ u c) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun x => (x ∘ κ, cN κ x)
      invFun := fun p => glueN κ p.1 p.2
      left_inv := fun x => glueN_eta κ x
      right_inv := fun p => by
        obtain ⟨u, c⟩ := p
        simp only [glueN_ι, glueN_c] } _ _ (fun x => ?_)
  simp only [Equiv.coe_fn_mk]
  rw [glueN_eta]

lemma not_mem_e'_of_ι (ι : V ↪ N) (e0 : I ↪ V) (s : Cm e0) : ι s.1 ∉ Set.range (e0.trans ι) := by
  rintro ⟨j, hj⟩
  exact s.2 ⟨j, ι.injective hj⟩

lemma not_mem_e'_of_c (ι : V ↪ N) (e0 : I ↪ V) (c : Cm ι) : c.1 ∉ Set.range (e0.trans ι) := by
  rintro ⟨j, hj⟩
  exact c.2 ⟨e0 j, hj⟩

lemma invι_not_mem (ι : V ↪ N) (e0 : I ↪ V) (v : Cm (e0.trans ι)) (h : v.1 ∈ Set.range ι) :
    invι ι v.1 h ∉ Set.range e0 := by
  rintro ⟨j, hj⟩
  apply v.2
  refine ⟨j, ?_⟩
  simp only [Function.Embedding.trans_apply, hj, ι_invι]

noncomputable def cmEquiv (ι : V ↪ N) (e0 : I ↪ V) : Cm (e0.trans ι) ≃ (Cm e0 ⊕ Cm ι) where
  toFun v := if h : v.1 ∈ Set.range ι then Sum.inl ⟨invι ι v.1 h, invι_not_mem ι e0 v h⟩
    else Sum.inr ⟨v.1, h⟩
  invFun := Sum.elim (fun s => ⟨ι s.1, not_mem_e'_of_ι ι e0 s⟩)
    (fun c => ⟨c.1, not_mem_e'_of_c ι e0 c⟩)
  left_inv v := by
    by_cases h : v.1 ∈ Set.range ι
    · simp only [dif_pos h, Sum.elim_inl]
      exact Subtype.ext (ι_invι ι v.1 h)
    · simp only [dif_neg h, Sum.elim_inr]
  right_inv p := by
    rcases p with s | c
    · have h1 : ∀ h : ι s.1 ∈ Set.range ι, invι ι (ι s.1) h = s.1 := fun h => invι_ι ι s.1
      simp [h1]
    · have h2 := c.2
      simp [h2]

lemma b_split (ι : V ↪ N) (e0 : I ↪ V) (x x' : N → F) :
    (rc e0 (x ∘ ι) = rc e0 (x' ∘ ι) ∧ cN ι x = cN ι x') ↔
      cN (e0.trans ι) x = cN (e0.trans ι) x' := by
  constructor
  · rintro ⟨h1, h2⟩
    funext v
    by_cases h : v.1 ∈ Set.range ι
    · have := congrFun h1 ⟨invι ι v.1 h, invι_not_mem ι e0 v h⟩
      simp only [rc, Function.comp_apply, ι_invι] at this
      exact this
    · exact congrFun h2 ⟨v.1, h⟩
  · intro h
    refine ⟨funext fun s => ?_, funext fun c => ?_⟩
    · exact congrFun h ⟨ι s.1, not_mem_e'_of_ι ι e0 s⟩
    · exact congrFun h ⟨c.1, not_mem_e'_of_c ι e0 c⟩

open Classical in
noncomputable def alphaL (ι : V ↪ N) (e0 : I ↪ V) (α : Cm e0 → Bool) : Cm (e0.trans ι) → Bool :=
  fun v => if h : v.1 ∈ Set.range ι then α ⟨invι ι v.1 h, invι_not_mem ι e0 v h⟩ else false

lemma initState_split (ι : V ↪ N) (e0 : I ↪ V) (α : Cm e0 → Bool) (z z' : N → F) :
    initState (alphaL ι e0 α) (cN (e0.trans ι) z) (cN (e0.trans ι) z') =
      initState α (rc e0 (z ∘ ι)) (rc e0 (z' ∘ ι)) *
        (if cN ι z = 0 ∧ cN ι z' = 0 then 1 else 0) := by
  classical
  simp only [initState, Matrix.of_apply]
  rw [← Fintype.prod_equiv (cmEquiv ι e0).symm _ _ (fun _ => rfl), Fintype.prod_sum_type]
  congr 1
  · refine Fintype.prod_congr _ _ (fun s => ?_)
    have hα : alphaL ι e0 α ((cmEquiv ι e0).symm (Sum.inl s)) = α s := by
      show alphaL ι e0 α ⟨ι s.1, not_mem_e'_of_ι ι e0 s⟩ = α s
      unfold alphaL
      rw [dif_pos ⟨s.1, rfl⟩]
      congr 1
      exact Subtype.ext (invι_ι ι s.1)
    rw [hα]
    rfl
  · have hc : ∀ c : Cm ι, alphaL ι e0 α ((cmEquiv ι e0).symm (Sum.inr c)) = false := by
      intro c
      show alphaL ι e0 α ⟨c.1, not_mem_e'_of_c ι e0 c⟩ = false
      unfold alphaL
      rw [dif_neg c.2]
    simp only [hc, Bool.false_eq_true, if_false]
    rw [Finset.prod_boole]
    have hiff : (∀ c ∈ (Finset.univ : Finset (Cm ι)),
        cN (e0.trans ι) z ((cmEquiv ι e0).symm (Sum.inr c)) = 0 ∧
          cN (e0.trans ι) z' ((cmEquiv ι e0).symm (Sum.inr c)) = 0) ↔
        (cN ι z = 0 ∧ cN ι z' = 0) := by
      constructor
      · intro h
        exact ⟨funext fun c => (h c (Finset.mem_univ _)).1,
          funext fun c => (h c (Finset.mem_univ _)).2⟩
      · rintro ⟨h1, h2⟩ c _
        exact ⟨congrFun h1 c, congrFun h2 c⟩
    by_cases h : cN ι z = 0 ∧ cN ι z' = 0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

end WF0

section WF1

variable {N V I : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1000000 in
lemma lift_appliesInit (ι : V ↪ N) (e0 : I ↪ V) (O : SupOp F V V) (h : AppliesInit O e0) :
    AppliesInit (liftStep ι true O) (e0.trans ι) := by
  classical
  obtain ⟨α, O', hO⟩ := h
  refine ⟨alphaL ι e0 α, O', fun A B => ?_⟩
  ext z z'
  rw [sup_apply_eq (liftStep ι true O) _ z z']
  set C0 : ℂ := initState α (rc e0 (z ∘ ι)) (rc e0 (z' ∘ ι)) *
    (if cN ι z = 0 ∧ cN ι z' = 0 then 1 else 0) with hC0
  have hterm : ∀ x x' : N → F, liouville (liftStep ι true O) (z, z') (x, x') *
      joinOp (e0.trans ι) A B x x' =
      if cN (e0.trans ι) x = cN (e0.trans ι) x' then
        O' (Matrix.single (x ∘ (e0.trans ι)) (x' ∘ (e0.trans ι)) 1) (z ∘ (e0.trans ι))
          (z' ∘ (e0.trans ι)) * A (x ∘ (e0.trans ι)) (x' ∘ (e0.trans ι)) *
          B (cN (e0.trans ι) x) (cN (e0.trans ι) x') * C0
      else 0 := by
    intro x x'
    rw [liftStep_eq, liouville_placeS]
    simp only [if_true]
    rw [liouville_initZ, lio_init e0 O α O' hO]
    simp only [joinOp, Matrix.of_apply]
    have hb := b_split ι e0 x x'
    by_cases h1 : rc e0 (x ∘ ι) = rc e0 (x' ∘ ι)
    · by_cases h2 : cN ι x = cN ι x'
      · rw [if_pos (hb.mp ⟨h1, h2⟩), if_pos h1, hC0]
        by_cases h3 : cN ι z = 0 ∧ cN ι z' = 0
        · rw [if_pos ⟨h3.1, h3.2, h2⟩, if_pos h3]
          change _ = O' (Matrix.single ((x ∘ ι) ∘ e0) ((x' ∘ ι) ∘ e0) 1) ((z ∘ ι) ∘ e0)
            ((z' ∘ ι) ∘ e0) * A (x ∘ ⇑(e0.trans ι)) (x' ∘ ⇑(e0.trans ι)) * B (fun v => x v.1)
            (fun v => x' v.1) * (initState α (rc e0 (z ∘ ι)) (rc e0 (z' ∘ ι)) * 1)
          ring
        · rw [if_neg (fun h => h3 ⟨h.1, h.2.1⟩), if_neg h3]
          ring
      · rw [if_neg (fun h => h2 ((hb.mpr h).2)), if_pos h1]
        rw [if_neg (fun h => h2 h.2.2)]
        ring
    · rw [if_neg (fun h => h1 ((hb.mpr h).1)), if_neg h1]
      ring
  simp only [hterm]
  rw [sum_glue (e0.trans ι)]
  simp only [sum_glue (e0.trans ι) (fun x' => if cN (e0.trans ι) _ = cN (e0.trans ι) x' then _ else _)]
  simp only [glueN_ι, glueN_c]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hR : joinOp (e0.trans ι) (O' A) (Matrix.trace B • initState (alphaL ι e0 α)) z z' =
      (∑ a, ∑ a', O' (Matrix.single a a' 1) (z ∘ ⇑(e0.trans ι)) (z' ∘ ⇑(e0.trans ι)) * A a a') *
        ((∑ b, B b b) * C0) := by
    simp only [joinOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sup_apply_eq O' A]
    have hI := initState_split ι e0 α z z'
    change _ * (Matrix.trace B * initState (alphaL ι e0 α) (cN (e0.trans ι) z)
      (cN (e0.trans ι) z')) = _
    rw [hI, hC0]
    rfl
  rw [hR, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

end WF1

section WF

variable {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
  {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ}

lemma seq_wellFormed (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (hW0 : (Q ⟨0, Nat.succ_pos n⟩).IsWellFormed) : (seqComp ι Q).IsWellFormed := by
  obtain ⟨h0, hinit⟩ := hW0
  have hpos : 0 < ∑ i, T i := lt_of_lt_of_le h0
    (Finset.single_le_sum (f := T) (fun i _ => Nat.zero_le (T i))
      (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))))
  refine ⟨hpos, fun ζ => ?_⟩
  have ht : (⟨0, hpos⟩ : Fin (∑ i, T i)) =
      finSigmaFinEquiv (⟨⟨0, Nat.succ_pos n⟩, ⟨0, h0⟩⟩ : (j : Fin (n + 1)) × Fin (T j)) := by
    apply Fin.ext
    rw [fse_val]
    simp
  rw [ht, seq_step]
  exact lift_appliesInit (ι ⟨0, Nat.succ_pos n⟩) (Q ⟨0, Nat.succ_pos n⟩).inE _ (hinit _)

end WF

end G331

open G330 G331 L317 in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
    {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {B K K' : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] [∀ j, Fintype (K' j)] [∀ j, DecidableEq (K' j)]
    {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ}
    (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Erun : ∀ i : Fin (n + 1), Set (Finset (V i × Fin (T i))))
    (Din : ∀ i : Fin (n + 1), DecoratedCode F (B i) (K i) (K' i))
    (Dout : ∀ i : Fin (n + 1), DecoratedCode F (B (i + 1)) (K (i + 1)) (K' (i + 1)))
    (Ob : ∀ i : Fin (n + 1), Set (SupOp F (K i) (K (i + 1))))
    (hG : ∀ i, IsFTGadget (Q i) (Erun i) (Din i) (Dout i) (Ob i))
    (hN : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Q i).outE.trans (ι i) = (Q ⟨i.val + 1, h⟩).inE.trans (ι ⟨i.val + 1, h⟩))
    (hC : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Dout i).toEncodedCode.Same (Din ⟨i.val + 1, h⟩).toEncodedCode)
    (hΓ : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Dout i).Γ ⊆ (Din ⟨i.val + 1, h⟩).Γ)
    (hE : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Din ⟨i.val + 1, h⟩).E ⊆ (Dout i).E) :
    IsFTGadget (seqComp ι Q) (seqBad ι Erun) (Din ⟨0, Nat.succ_pos n⟩) (Dout (Fin.last n))
        (chainComp n Ob) ∧
      (IsMending (Q ⟨0, Nat.succ_pos n⟩) (Erun ⟨0, Nat.succ_pos n⟩) (Din ⟨0, Nat.succ_pos n⟩)
          (Dout ⟨0, Nat.succ_pos n⟩) (Ob ⟨0, Nat.succ_pos n⟩) →
        IsMending (seqComp ι Q) (seqBad ι Erun) (Din ⟨0, Nat.succ_pos n⟩) (Dout (Fin.last n))
          (chainComp n Ob)) := by
  classical
  have hW : ∀ i, (Q i).IsWellFormed := fun i => (hG i).1
  have hFT : IsFTGadget (seqComp ι Q) (seqBad ι Erun) (Din ⟨0, Nat.succ_pos n⟩)
      (Dout (Fin.last n)) (chainComp n Ob) := by
    refine ⟨seq_wellFormed ι Q (hW _), (hG _).2.1, (hG _).2.2.1, ?_⟩
    intro ℓ ρ σ hσ Fa hFa ζ
    obtain ⟨m, α, P, hP, hFaeq, havoid⟩ := hFa
    refine run_span (seqComp ι Q) ζ σ (fun t => Set.range (P t)) _ ?_ Fa ?_
    · intro G hG'
      choose idx hidx using hG'
      have hGe : G = fun t => P t (idx t) := funext (fun t => (hidx t).symm)
      subst hGe
      rw [seq_run ι Q hW hN _ ζ σ]
      exact seq_dev ι Q Erun Din Dout Ob hG hC hΓ hE _ (fun t => hP t (idx t)) (havoid idx) ζ ℓ ρ
        σ hσ n (Nat.lt_succ_self n)
    · intro t
      rw [hFaeq t]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨hFT, fun hM => ⟨hFT, ?_⟩⟩
  intro ℓ ρ σ hσ Fa hFa ζ
  obtain ⟨m, α, P, hP, hFaeq, havoid⟩ := hFa
  have hmem : (seqComp ι Q).corruptedRun Fa ζ (Fin ℓ) σ ∈ mendSub (fun Lg => Submodule.span ℂ
      {τ | IsPauliDev (extBad (Dout (Fin.last n)).E (Fin ℓ))
        ((Dout (Fin.last n)).encSet (Fin ℓ) (logicalImage (compRight (chainComp n Ob) Lg)
          (Fin ℓ) ρ)) τ}) := by
    refine run_span (seqComp ι Q) ζ σ (fun t => Set.range (P t)) _ ?_ Fa ?_
    · intro G hG'
      choose idx hidx using hG'
      have hGe : G = fun t => P t (idx t) := funext (fun t => (hidx t).symm)
      subst hGe
      rw [seq_run ι Q hW hN _ ζ σ]
      exact seq_mend ι Q Erun Din Dout Ob hG hM hC hΓ hE _ (fun t => hP t (idx t)) (havoid idx) ζ
        ℓ ρ σ hσ n (Nat.lt_succ_self n)
    · intro t
      rw [hFaeq t]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨r, σs, Ls, h1, h2⟩ := hmem
  exact ⟨r, σs, Ls, h1, h2⟩
