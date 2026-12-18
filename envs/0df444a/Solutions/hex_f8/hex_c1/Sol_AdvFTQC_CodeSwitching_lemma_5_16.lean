-- Prove2me | solution 1 for AdvFTQC.CodeSwitching.lemma_5_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:27:05.275877+00:00
-- url     : https://prove2.me/submissions/e96ffe3a-eb55-4c6f-b3b7-b0c152c82a44

import Mathlib
import Definitions.hex_1a.hex_30.Def_AdvFTQC_CodeSwitching_Qudits
import Definitions.hex_0b.hex_a5.Def_AdvFTQC_CodeSwitching_Codes
import Definitions.hex_74.hex_b1.Def_AdvFTQC_CodeSwitching_Circuits
import Definitions.hex_cd.hex_00.Def_AdvFTQC_CodeSwitching_GateSet
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open scoped BigOperators Matrix

open AdvFTQC.CodeSwitching

namespace C513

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

section Algebra

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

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

variable {X : Type} [Fintype X] [DecidableEq X]

lemma pauli_mul (a b a' b' : X → F) :
    pauli a b * pauli a' b' = traceChar F (b ⬝ᵥ a') • pauli (a + a') (b + b') := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]
  simp only [pauli_apply]
  rw [Finset.sum_eq_single (x + a')]
  · rw [if_pos rfl]
    by_cases h : y = x + a' + a
    · have h' : y = x + (a + a') := by rw [h]; abel
      rw [if_pos h, if_pos h', mul_comm, ← traceChar_add, ← traceChar_add]
      congr 1
      simp only [dotProduct_add, add_dotProduct]
      ring
    · have h' : ¬ y = x + (a + a') := by intro h2; apply h; rw [h2]; abel
      rw [if_neg h, if_neg h', zero_mul, mul_zero]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauli_conjTranspose (a b : X → F) :
    (pauli a b)ᴴ = traceChar F (b ⬝ᵥ a) • pauli (-a) (-b) := by
  ext y x
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, pauli_apply, pauli_apply, smul_eq_mul]
  by_cases h : x = y + a
  · have h' : y = x + -a := by rw [h]; abel
    rw [if_pos h, if_pos h', star_traceChar, ← traceChar_add]
    congr 1
    rw [h']
    simp only [dotProduct_add, neg_dotProduct, dotProduct_neg]
    ring
  · have h' : ¬ y = x + -a := by intro h2; apply h; rw [h2]; abel
    rw [if_neg h, if_neg h', star_zero, mul_zero]

lemma pauli_zero : (pauli (0 : X → F) 0) = 1 := by
  ext y x
  rw [pauli_apply, Matrix.one_apply]
  simp [traceChar_zero]

lemma pauli_comm (a b c d : X → F) :
    pauli c d * pauli a b = traceChar F (d ⬝ᵥ a - b ⬝ᵥ c) • (pauli a b * pauli c d) := by
  rw [pauli_mul, pauli_mul, smul_smul, ← traceChar_add]
  congr 1
  · congr 1
    ring
  · rw [add_comm a c, add_comm b d]

/-- Tensor product of an operator with the identity, as an `opSum`. -/
lemma opSum_pauli {L : Type} [Fintype L] [DecidableEq L] (a b : X → F) (a' b' : L → F) :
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

lemma mul_single_mul' (A B : Op F X) (x y z w : X → F) :
    (A * (Matrix.single x y (1 : ℂ) * B)) z w = A z x * B y w := mul_single_mul A B x y z w

lemma liouville_sandwich (A B : Op F X) (zz ww : (X → F) × (X → F)) :
    liouville (sandwich A B) zz ww = A zz.1 ww.1 * B ww.2 zz.2 := by
  show ((A * (Matrix.single ww.1 ww.2 (1 : ℂ) * B) : Op F X)) zz.1 zz.2 = _
  exact mul_single_mul A B _ _ _ _

lemma liouville_id {L : Type} [Fintype L] [DecidableEq L] (zz ww : (L → F) × (L → F)) :
    liouville (LinearMap.id : SupOp F L L) zz ww = if ww.1 = zz.1 ∧ ww.2 = zz.2 then 1 else 0 := by
  show (Matrix.single ww.1 ww.2 (1 : ℂ)) zz.1 zz.2 = _
  rw [Matrix.single_apply]

/-- `(U ρ V) ⊗ I`. -/
lemma tensorId_sandwich {L : Type} [Fintype L] [DecidableEq L] (A B : Op F X) :
    tensorId (sandwich A B) L = sandwich (opSum A 1) (opSum B 1) := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  show (∑ x, ∑ x', liouville (sandwich A B) (y ∘ Sum.inl, y' ∘ Sum.inl)
      (x ∘ Sum.inl, x' ∘ Sum.inl) *
      liouville (LinearMap.id : SupOp F L L) (y ∘ Sum.inr, y' ∘ Sum.inr)
        (x ∘ Sum.inr, x' ∘ Sum.inr) * ρ x x') =
      ((opSum A (1 : Op F L) * (ρ * opSum B (1 : Op F L)) : Op F (X ⊕ L))) y y'
  simp only [liouville_sandwich, liouville_id]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  simp only [opSum, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : x ∘ Sum.inr = y ∘ Sum.inr
  · by_cases h2 : x' ∘ Sum.inr = y' ∘ Sum.inr
    · rw [if_pos ⟨h1, h2⟩, if_pos h1.symm, if_pos h2]
      ring
    · rw [if_neg (fun h => h2 h.2), if_neg h2]
      ring
  · rw [if_neg (fun h => h1 h.1), if_neg (Ne.symm h1)]
    ring

lemma opSum_one_pauli {L : Type} [Fintype L] [DecidableEq L] :
    (1 : Op F L) = pauli 0 0 := pauli_zero.symm

lemma opSum_conjTranspose {L : Type} [Fintype L] [DecidableEq L] (A : Op F X) :
    opSum Aᴴ (1 : Op F L) = (opSum A (1 : Op F L))ᴴ := by
  ext y x
  simp only [opSum, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_mul']
  by_cases h : y ∘ Sum.inr = x ∘ Sum.inr
  · rw [if_pos h, if_pos h.symm]
    simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    simp

lemma tensorId_add {L : Type} [Fintype L] [DecidableEq L] (O₁ O₂ : SupOp F X X) :
    tensorId (O₁ + O₂) L = tensorId O₁ L + tensorId O₂ L := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  simp only [tensorId, supSum, ofLiouville, liouville, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, LinearMap.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma tensorId_smul {L : Type} [Fintype L] [DecidableEq L] (c : ℂ) (O : SupOp F X X) :
    tensorId (c • O) L = c • tensorId O L := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  simp only [tensorId, supSum, ofLiouville, liouville, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  ring

lemma tensorId_sum {L : Type} [Fintype L] [DecidableEq L] {ι : Type} (s : Finset ι)
    (α : ι → ℂ) (O : ι → SupOp F X X) :
    tensorId (∑ i ∈ s, α i • O i) L = ∑ i ∈ s, α i • tensorId (O i) L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply LinearMap.ext
    intro ρ
    ext y y'
    simp [tensorId, supSum, ofLiouville, liouville]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorId_add, tensorId_smul, ih]

end Algebra

section Gates

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {V : Type} [Fintype V] [DecidableEq V]

lemma sandwich_apply' (U W ρ : Op F V) : sandwich U W ρ = U * (ρ * W) := rfl

lemma sandwich_pauliX_apply (s : V → F) (ρ : Op F V) (y y' : V → F) :
    sandwich (pauli s 0) (pauli s 0)ᴴ ρ y y' = ρ (y - s) (y' - s) := by
  rw [sandwich_apply', Matrix.mul_apply, Finset.sum_eq_single (y - s)]
  · rw [pauli_apply, if_pos (by abel), Matrix.mul_apply, Finset.sum_eq_single (y' - s)]
    · rw [Matrix.conjTranspose_apply, pauli_apply, if_pos (by abel)]
      simp [traceChar_zero]
    · intro w _ hw
      rw [Matrix.conjTranspose_apply, pauli_apply, if_neg (fun h => hw (by rw [h]; abel)),
        star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [pauli_apply, if_neg (fun h => hz (by rw [h]; abel)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sandwich_pauliZ_apply (s : V → F) (ρ : Op F V) (y y' : V → F) :
    sandwich (pauli 0 s) (pauli 0 s)ᴴ ρ y y' =
      traceChar F (s ⬝ᵥ y) * ρ y y' * star (traceChar F (s ⬝ᵥ y')) := by
  rw [sandwich_apply', Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [pauli_apply, if_pos (by abel), Matrix.mul_apply, Finset.sum_eq_single y']
    · rw [Matrix.conjTranspose_apply, pauli_apply, if_pos (by abel)]
      ring
    · intro w _ hw
      rw [Matrix.conjTranspose_apply, pauli_apply, if_neg (fun h => hw (by rw [h]; abel)),
        star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [pauli_apply, if_neg (fun h => hz (by rw [h]; abel)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma range_unitEmb (v : V) (u : V) : u ∈ Set.range (unitEmb v) ↔ u = v := by
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨(), rfl⟩

lemma cond_iff (y x : V → F) (v : V) (b : F) :
    (y v = x v + b ∧ ∀ u, u ≠ v → y u = x u) ↔ x = y - (Pi.single v b : V → F) := by
  constructor
  · rintro ⟨h1, h2⟩
    funext u
    by_cases hu : u = v
    · subst hu
      simp [h1]
    · simp [Pi.single_apply, hu, h2 u hu]
  · rintro rfl
    refine ⟨by simp, fun u hu => by simp [Pi.single_apply, hu]⟩

lemma placeSup_apply (e : Unit ↪ V) (O : SupOp F Unit Unit) (ρ : Op F V) (y y' : V → F) :
    placeSup e O ρ y y' = ∑ x, ∑ x', liouville O (y ∘ e, y' ∘ e) (x ∘ e, x' ∘ e) *
      (if ∀ u, u ∉ Set.range e → y u = x u ∧ y' u = x' u then 1 else 0) * ρ x x' := rfl

lemma ite_prod3 (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (α β r : ℂ) :
    ((if P then α else 0) * star (if Q then β else 0) * (if R then (1 : ℂ) else 0)) * r =
      if P ∧ Q ∧ R then α * star β * r else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

lemma placeSup_gateX (v : V) (b : F) :
    placeSup (unitEmb v) (sandwich (gateX b) (gateX b)ᴴ) =
      sandwich (pauli (Pi.single v b) 0) (pauli (Pi.single v b) 0)ᴴ := by
  classical
  apply LinearMap.ext
  intro ρ
  ext y y'
  rw [sandwich_pauliX_apply, placeSup_apply]
  have hg : ∀ z w : V → F, gateX b (z ∘ unitEmb v) (w ∘ unitEmb v) =
      if z v = w v + b then (1 : ℂ) else 0 := by
    intro z w
    have hu : ∀ z : V → F, z ∘ unitEmb v = fun _ => z v := fun z => rfl
    rw [hu, hu]
    simp only [gateX, Matrix.of_apply]
  have hr : ∀ x x' : V → F, (∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u) ↔
      (∀ u, u ≠ v → y u = x u) ∧ (∀ u, u ≠ v → y' u = x' u) := by
    intro x x'
    simp only [range_unitEmb]
    exact ⟨fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩,
      fun h u hu => ⟨h.1 u hu, h.2 u hu⟩⟩
  have key : ∀ x x' : V → F, liouville (sandwich (gateX b) (gateX b)ᴴ)
      (y ∘ unitEmb v, y' ∘ unitEmb v) (x ∘ unitEmb v, x' ∘ unitEmb v) *
      (if ∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u then 1 else 0) * ρ x x' =
      if x = y - (Pi.single v b : V → F) ∧ x' = y' - (Pi.single v b : V → F) then ρ x x' else 0 := by
    intro x x'
    rw [liouville_sandwich]
    simp only [Matrix.conjTranspose_apply, hg]
    rw [ite_prod3]
    have hiff : (y v = x v + b ∧ y' v = x' v + b ∧
        (∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u)) ↔
        (x = y - (Pi.single v b : V → F) ∧ x' = y' - (Pi.single v b : V → F)) := by
      rw [hr, ← cond_iff, ← cond_iff]
      tauto
    by_cases hc : x = y - (Pi.single v b : V → F) ∧ x' = y' - (Pi.single v b : V → F)
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      simp
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  simp only [key]
  rw [Finset.sum_eq_single (y - (Pi.single v b : V → F))]
  · rw [Finset.sum_eq_single (y' - (Pi.single v b : V → F))]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro x' _ hx'
      rw [if_neg (fun h => hx' h.2)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro x' _
    rw [if_neg (fun h => hx h.1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma placeSup_gateZ (v : V) (b : F) :
    placeSup (unitEmb v) (sandwich (gateZ b) (gateZ b)ᴴ) =
      sandwich (pauli 0 (Pi.single v b)) (pauli 0 (Pi.single v b))ᴴ := by
  classical
  apply LinearMap.ext
  intro ρ
  ext y y'
  rw [sandwich_pauliZ_apply, placeSup_apply]
  have hdot : ∀ z : V → F, Pi.single v b ⬝ᵥ z = b * z v := by
    intro z
    simp [dotProduct, Pi.single_apply]
  rw [hdot, hdot]
  have hg : ∀ z w : V → F, gateZ b (z ∘ unitEmb v) (w ∘ unitEmb v) =
      if z v = w v then traceChar F (b * w v) else 0 := by
    intro z w
    have hu : ∀ z : V → F, z ∘ unitEmb v = fun _ => z v := fun z => rfl
    rw [hu, hu]
    simp only [gateZ, Matrix.of_apply]
    by_cases h : z v = w v
    · have : (fun _ : Unit => z v) = fun _ : Unit => w v := by funext _; exact h
      rw [if_pos this, if_pos h]
    · have : ¬ (fun _ : Unit => z v) = fun _ : Unit => w v := fun h2 => h (congrFun h2 ())
      rw [if_neg this, if_neg h]
  have hr : ∀ x x' : V → F, (∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u) ↔
      (∀ u, u ≠ v → y u = x u) ∧ (∀ u, u ≠ v → y' u = x' u) := by
    intro x x'
    simp only [range_unitEmb]
    exact ⟨fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩,
      fun h u hu => ⟨h.1 u hu, h.2 u hu⟩⟩
  have e1 : ∀ z w : V → F, (z v = w v ∧ ∀ u, u ≠ v → z u = w u) ↔ w = z := by
    intro z w
    constructor
    · rintro ⟨h1, h2⟩
      funext u
      by_cases hu : u = v
      · subst hu
        exact h1.symm
      · exact (h2 u hu).symm
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩
  have key : ∀ x x' : V → F, liouville (sandwich (gateZ b) (gateZ b)ᴴ)
      (y ∘ unitEmb v, y' ∘ unitEmb v) (x ∘ unitEmb v, x' ∘ unitEmb v) *
      (if ∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u then 1 else 0) * ρ x x' =
      if x = y ∧ x' = y' then
        traceChar F (b * x v) * star (traceChar F (b * x' v)) * ρ x x' else 0 := by
    intro x x'
    rw [liouville_sandwich]
    simp only [Matrix.conjTranspose_apply, hg]
    rw [ite_prod3]
    have hiff : (y v = x v ∧ y' v = x' v ∧
        (∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u)) ↔ (x = y ∧ x' = y') := by
      rw [hr, ← e1, ← e1]
      tauto
    by_cases hc : x = y ∧ x' = y'
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  simp only [key]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y']
    · rw [if_pos ⟨rfl, rfl⟩]
      ring
    · intro x' _ hx'
      rw [if_neg (fun h => hx' h.2)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro x' _
    rw [if_neg (fun h => hx h.1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sandwich_comp (A B C D : Op F V) :
    sandwich A B ∘ₗ sandwich C D = sandwich (A * C) (D * B) := by
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.coe_comp, Function.comp_apply, sandwich_apply']
  simp only [Matrix.mul_assoc]

lemma layerSup_X (ζ : Empty → ℂ) (c : V → F) (l : List V) :
    layerSup (l.map fun v => (Gate.pauliX (c v) v : Gate F V Empty)) ζ =
      sandwich (pauli (l.map fun v => Pi.single v (c v)).sum 0)
        (pauli (l.map fun v => Pi.single v (c v)).sum 0)ᴴ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, pauli_zero, Matrix.conjTranspose_one]
    apply LinearMap.ext
    intro ρ
    simp [layerSup, sandwich_apply']
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons]
    show (Gate.pauliX (c v) v : Gate F V Empty).sup ζ ∘ₗ
      layerSup (l.map fun v => (Gate.pauliX (c v) v : Gate F V Empty)) ζ = _
    rw [ih]
    show placeSup (unitEmb v) (sandwich (gateX (c v)) (gateX (c v))ᴴ) ∘ₗ _ = _
    rw [placeSup_gateX, sandwich_comp, ← Matrix.conjTranspose_mul, pauli_mul]
    simp [traceChar_zero]

lemma layerSup_Z (ζ : Empty → ℂ) (c : V → F) (l : List V) :
    layerSup (l.map fun v => (Gate.pauliZ (c v) v : Gate F V Empty)) ζ =
      sandwich (pauli 0 (l.map fun v => Pi.single v (c v)).sum)
        (pauli 0 (l.map fun v => Pi.single v (c v)).sum)ᴴ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, pauli_zero, Matrix.conjTranspose_one]
    apply LinearMap.ext
    intro ρ
    simp [layerSup, sandwich_apply']
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons]
    show (Gate.pauliZ (c v) v : Gate F V Empty).sup ζ ∘ₗ
      layerSup (l.map fun v => (Gate.pauliZ (c v) v : Gate F V Empty)) ζ = _
    rw [ih]
    show placeSup (unitEmb v) (sandwich (gateZ (c v)) (gateZ (c v))ᴴ) ∘ₗ _ = _
    rw [placeSup_gateZ, sandwich_comp, ← Matrix.conjTranspose_mul, pauli_mul]
    simp [traceChar_zero]

lemma sum_single_toList (c : V → F) :
    ((Finset.univ : Finset V).toList.map fun v => Pi.single v (c v)).sum = c := by
  rw [Finset.sum_map_toList]
  exact Finset.univ_sum_single c

end Gates

section Encoding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] {L : Type} [Fintype L] [DecidableEq L]

/-- The extended encoding isometry. -/
noncomputable def Wm (D : DecoratedCode F V K K') (L : Type) [Fintype L] [DecidableEq L] :
    Matrix ((V ⊕ L) → F) (((K ⊕ K') ⊕ L) → F) ℂ := Matrix.of fun y x =>
  D.isometry (y ∘ Sum.inl) (x ∘ Sum.inl) * (if y ∘ Sum.inr = x ∘ Sum.inr then 1 else 0)

def regOf (x : ((K ⊕ K') ⊕ L) → F) : (K ⊕ L) → F :=
  Sum.elim (fun k => x (Sum.inl (Sum.inl k))) (fun l => x (Sum.inr l))

def gaugeOf (x : ((K ⊕ K') ⊕ L) → F) : K' → F := fun k => x (Sum.inl (Sum.inr k))

noncomputable def Gm (ρ : Op F (K ⊕ L)) (γ : Op F K') : Op F ((K ⊕ K') ⊕ L) :=
  Matrix.of fun x x' => ρ (regOf x) (regOf x') * γ (gaugeOf x) (gaugeOf x')

lemma encodeExt_eq (D : DecoratedCode F V K K') (ρ : Op F (K ⊕ L)) (γ : Op F K') :
    D.encodeExt L ρ γ = Wm D L * Gm ρ γ * (Wm D L)ᴴ := rfl

lemma encodeExt_apply (D : DecoratedCode F V K K') (ρ : Op F (K ⊕ L)) (γ : Op F K')
    (y y' : (V ⊕ L) → F) :
    D.encodeExt L ρ γ y y' =
      ∑ x', (∑ x, Wm D L y x * Gm ρ γ x x') * star (Wm D L y' x') := by
  rw [encodeExt_eq, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma Wm_shift (D : DecoratedCode F V K K') (a : K → F) (y : (V ⊕ L) → F)
    (x : ((K ⊕ K') ⊕ L) → F) :
    Wm D L (y - Sum.elim (D.enc (Sum.elim a (0 : K' → F))) (0 : L → F)) x =
      Wm D L y (x + Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) := by
  simp only [Wm, Matrix.of_apply, EncodedCode.isometry]
  have h1 : (y - Sum.elim (D.enc (Sum.elim a (0 : K' → F))) (0 : L → F)) ∘ Sum.inl - D.enc (x ∘ Sum.inl) =
      y ∘ Sum.inl - D.enc ((x + Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) ∘ Sum.inl) := by
    have : (x + Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) ∘ Sum.inl =
        x ∘ Sum.inl + Sum.elim a (0 : K' → F) := by
      funext z
      cases z <;> simp
    rw [this, map_add]
    funext v
    simp only [Pi.sub_apply, Function.comp_apply, Sum.elim_inl, Pi.add_apply]
    ring
  have h2 : (y - Sum.elim (D.enc (Sum.elim a (0 : K' → F))) (0 : L → F)) ∘ Sum.inr = y ∘ Sum.inr := by
    funext l
    simp
  have h3 : (x + Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) ∘ Sum.inr = x ∘ Sum.inr := by
    funext l
    simp
  rw [h1, h2, h3]

lemma regOf_sub (a : K → F) (x : ((K ⊕ K') ⊕ L) → F) :
    regOf (x - Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) = regOf x - Sum.elim a (0 : L → F) := by
  funext z
  cases z <;> simp [regOf]

lemma regOf_add (a : K → F) (x : ((K ⊕ K') ⊕ L) → F) :
    regOf (x + Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) = regOf x + Sum.elim a (0 : L → F) := by
  funext z
  cases z <;> simp [regOf]

lemma gaugeOf_add (a : K → F) (x : ((K ⊕ K') ⊕ L) → F) :
    gaugeOf (x + Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) = gaugeOf x := by
  funext z
  simp [gaugeOf]

lemma gaugeOf_sub (a : K → F) (x : ((K ⊕ K') ⊕ L) → F) :
    gaugeOf (x - Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)) = gaugeOf x := by
  funext z
  simp [gaugeOf]

/-- Transversal `X^c` with `c = Enc(a, 0)` acts on the encoded state as the logical `X^a`. -/
lemma encode_X (D : DecoratedCode F V K K') (a : K → F) (ρ : Op F (K ⊕ L)) (γ : Op F K') :
    sandwich (pauli (Sum.elim (D.enc (Sum.elim a (0 : K' → F))) (0 : L → F)) 0)
        (pauli (Sum.elim (D.enc (Sum.elim a (0 : K' → F))) (0 : L → F)) 0)ᴴ (D.encodeExt L ρ γ) =
      D.encodeExt L (sandwich (pauli (Sum.elim a (0 : L → F)) 0)
        (pauli (Sum.elim a (0 : L → F)) 0)ᴴ ρ) γ := by
  ext y y'
  rw [sandwich_pauliX_apply, encodeExt_apply, encodeExt_apply]
  simp only [Wm_shift]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)))]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp only [Equiv.coe_addRight]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Sum.elim (Sum.elim a (0 : K' → F)) (0 : L → F)))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Equiv.coe_addRight]
  congr 1
  simp only [Gm, Matrix.of_apply, sandwich_pauliX_apply, regOf_add, gaugeOf_add, add_sub_cancel_right]

lemma dot_elim_zero {X Y : Type} [Fintype X] [Fintype Y] (b : X → F) (y : (X ⊕ Y) → F) :
    Sum.elim b 0 ⬝ᵥ y = b ⬝ᵥ (y ∘ Sum.inl) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Transversal `Z^b` with `b` dual to the logical `a` acts as the logical `Z^a`. -/
lemma encode_Z (D : DecoratedCode F V K K') (a : K → F) (b : V → F)
    (hb : ∀ x, ∀ s ∈ D.stab, b ⬝ᵥ (D.enc x + s) = a ⬝ᵥ (x ∘ Sum.inl))
    (ρ : Op F (K ⊕ L)) (γ : Op F K') :
    sandwich (pauli 0 (Sum.elim b (0 : L → F))) (pauli 0 (Sum.elim b (0 : L → F)))ᴴ
        (D.encodeExt L ρ γ) =
      D.encodeExt L (sandwich (pauli 0 (Sum.elim a (0 : L → F)))
        (pauli 0 (Sum.elim a (0 : L → F)))ᴴ ρ) γ := by
  have hW : ∀ y x, traceChar F (Sum.elim b (0 : L → F) ⬝ᵥ y) * Wm D L y x =
      Wm D L y x * traceChar F (Sum.elim a (0 : L → F) ⬝ᵥ regOf x) := by
    intro y x
    simp only [Wm, Matrix.of_apply, EncodedCode.isometry]
    by_cases h : y ∘ Sum.inl - D.enc (x ∘ Sum.inl) ∈ D.stab
    · rw [if_pos h]
      have h2 := hb (x ∘ Sum.inl) _ h
      rw [add_sub_cancel] at h2
      have h3 : Sum.elim b (0 : L → F) ⬝ᵥ y = Sum.elim a (0 : L → F) ⬝ᵥ regOf x := by
        rw [dot_elim_zero, dot_elim_zero, h2]
        rfl
      rw [h3]
      ring
    · rw [if_neg h]
      ring
  ext y y'
  rw [sandwich_pauliZ_apply, encodeExt_apply, encodeExt_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun x _ => ?_))
  have e1 := hW y x
  have e2 := congrArg star (hW y' x')
  simp only [star_mul'] at e2
  simp only [Gm, Matrix.of_apply, sandwich_pauliZ_apply]
  calc traceChar F (Sum.elim b (0 : L → F) ⬝ᵥ y) *
        (Wm D L y x * (ρ (regOf x) (regOf x') * γ (gaugeOf x) (gaugeOf x')) *
          star (Wm D L y' x')) * star (traceChar F (Sum.elim b (0 : L → F) ⬝ᵥ y'))
      = (traceChar F (Sum.elim b (0 : L → F) ⬝ᵥ y) * Wm D L y x) *
          (ρ (regOf x) (regOf x') * γ (gaugeOf x) (gaugeOf x')) *
          (star (traceChar F (Sum.elim b (0 : L → F) ⬝ᵥ y')) * star (Wm D L y' x')) := by ring
    _ = (Wm D L y x * traceChar F (Sum.elim a (0 : L → F) ⬝ᵥ regOf x)) *
          (ρ (regOf x) (regOf x') * γ (gaugeOf x) (gaugeOf x')) *
          (star (Wm D L y' x') * star (traceChar F (Sum.elim a (0 : L → F) ⬝ᵥ regOf x'))) := by
        rw [e1, e2]
    _ = _ := by ring

lemma exists_dualVec (D : EncodedCode F V K K') (hinj : Function.Injective D.encQ) (a : K → F) :
    ∃ b : V → F, ∀ x, ∀ s ∈ D.stab, b ⬝ᵥ (D.enc x + s) = a ⬝ᵥ (x ∘ Sum.inl) := by
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective D.encQ
    (LinearMap.ker_eq_bot.mpr hinj)
  let f : ((K ⊕ K') → F) →ₗ[F] F :=
    { toFun := fun x => a ⬝ᵥ (x ∘ Sum.inl)
      map_add' := fun x y => by
        show a ⬝ᵥ ((x + y) ∘ Sum.inl) = _
        rw [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, dotProduct_add]
      map_smul' := fun c x => by
        show a ⬝ᵥ ((c • x) ∘ Sum.inl) = _
        rw [show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl, dotProduct_smul]
        rfl }
  let φ : (V → F) →ₗ[F] F := f ∘ₗ h ∘ₗ D.stab.mkQ
  refine ⟨fun v => φ (Pi.single v 1), fun x s hs => ?_⟩
  have hφ : ∀ w : V → F, (fun v => φ (Pi.single v 1)) ⬝ᵥ w = φ w := by
    intro w
    conv_rhs => rw [pi_eq_sum_univ w]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [show (fun j => if v = j then (1 : F) else 0) = Pi.single v 1 from by
      funext j
      simp [Pi.single_apply, eq_comm]]
    ring
  rw [hφ]
  show f (h (D.stab.mkQ (D.enc x + s))) = a ⬝ᵥ (x ∘ Sum.inl)
  have h1 : D.stab.mkQ (D.enc x + s) = D.encQ x := by
    have h0 : D.stab.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hs
    rw [map_add, h0, add_zero]
    rfl
  rw [h1]
  have h2 : h (D.encQ x) = x := by
    have := congrArg (fun g => g x) hh
    simpa using this
  rw [h2]
  rfl

end Encoding

section Assembly

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma comp_refl_sum {L : Type} (z : (V ⊕ L) → F) :
    z ∘ ((Function.Embedding.refl V).sumMap (Function.Embedding.refl L)) = z := by
  funext w
  cases w <;> rfl

lemma mem_range_refl_sum {L : Type} (v : V ⊕ L) :
    v ∈ Set.range ((Function.Embedding.refl V).sumMap (Function.Embedding.refl L)) := by
  cases v with
  | inl x => exact ⟨Sum.inl x, rfl⟩
  | inr l => exact ⟨Sum.inr l, rfl⟩

lemma embedZero_refl {L : Type} [Fintype L] [DecidableEq L] (σ : Op F (V ⊕ L)) :
    embedZero ((Function.Embedding.refl V).sumMap (Function.Embedding.refl L)) σ = σ := by
  ext y y'
  simp only [embedZero, Matrix.of_apply]
  rw [comp_refl_sum, comp_refl_sum, if_pos (fun v hv => absurd (mem_range_refl_sum v) hv),
    mul_one]

lemma ptraceTo_refl {L : Type} [Fintype L] [DecidableEq L] (X : Op F (V ⊕ L)) :
    ptraceTo ((Function.Embedding.refl V).sumMap (Function.Embedding.refl L)) X = X := by
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, comp_refl_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · rw [if_pos ⟨rfl, rfl, fun v hv => absurd (mem_range_refl_sum v) hv⟩]
    · intro y' _ hy'
      rw [if_neg (fun h => hy' h.2.1)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro y' _
    rw [if_neg (fun h => hy h.1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma corruptedRun_one {M : Type} (Q : Circuit F V V V M 1)
    (hin : Q.inE = Function.Embedding.refl V) (hout : Q.outE = Function.Embedding.refl V)
    (Fa : Fin 1 → SupOp F V V) (ζ : M → ℂ) (L : Type) [Fintype L] [DecidableEq L]
    (σ : Op F (V ⊕ L)) :
    Q.corruptedRun Fa ζ L σ = tensorId (Fa 0) L (tensorId (Q.step 0 ζ) L σ) := by
  unfold Circuit.corruptedRun
  rw [hin, hout, embedZero_refl, ptraceTo_refl]
  rfl

lemma tensorId_pauliSandwich {X : Type} [Fintype X] [DecidableEq X] {L : Type} [Fintype L]
    [DecidableEq L] (a b a' b' : X → F) :
    tensorId (sandwich (pauli a b) (pauli a' b')) L =
      sandwich (pauli (Sum.elim a (0 : L → F)) (Sum.elim b 0))
        (pauli (Sum.elim a' (0 : L → F)) (Sum.elim b' 0)) := by
  rw [tensorId_sandwich, opSum_one_pauli, opSum_pauli, opSum_pauli]

lemma tensorId_pauliSandwich' {X : Type} [Fintype X] [DecidableEq X] {L : Type} [Fintype L]
    [DecidableEq L] (a b : X → F) :
    tensorId (sandwich (pauli a b) (pauli a b)ᴴ) L =
      sandwich (pauli (Sum.elim a (0 : L → F)) (Sum.elim b 0))
        (pauli (Sum.elim a (0 : L → F)) (Sum.elim b 0))ᴴ := by
  rw [tensorId_sandwich, opSum_conjTranspose, opSum_one_pauli, opSum_pauli]

lemma bracket {Y : Type} [Fintype Y] [DecidableEq Y] (E1 E2 E3 E4 U1 U2 a0 b0 a0' b0' : Y → F)
    (τ : Op F Y) : ∃ c : ℂ,
    pauli E1 E2 * ((pauli U1 U2 * ((pauli a0 b0 * (τ * pauli a0' b0')) * (pauli U1 U2)ᴴ)) *
      pauli E3 E4) =
    c • (pauli (E1 + a0) (E2 + b0) * ((pauli U1 U2 * (τ * (pauli U1 U2)ᴴ)) *
      pauli (a0' + E3) (b0' + E4))) := by
  have hUA := pauli_comm a0 b0 U1 U2
  have hUh := pauli_conjTranspose U1 U2
  have hBU0 := pauli_comm (-U1) (-U2) a0' b0'
  have hBU : pauli a0' b0' * (pauli U1 U2)ᴴ =
      traceChar F (b0' ⬝ᵥ (-U1) - (-U2) ⬝ᵥ a0') • ((pauli U1 U2)ᴴ * pauli a0' b0') := by
    rw [hUh, Matrix.mul_smul, hBU0, Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
  have hEA := pauli_mul E1 E2 a0 b0
  have hBE := pauli_mul a0' b0' E3 E4
  refine ⟨traceChar F (U2 ⬝ᵥ a0 - b0 ⬝ᵥ U1) * traceChar F (b0' ⬝ᵥ (-U1) - (-U2) ⬝ᵥ a0') *
    traceChar F (E2 ⬝ᵥ a0) * traceChar F (b0' ⬝ᵥ E3), ?_⟩
  calc pauli E1 E2 * ((pauli U1 U2 * ((pauli a0 b0 * (τ * pauli a0' b0')) * (pauli U1 U2)ᴴ)) *
        pauli E3 E4)
      = pauli E1 E2 * (pauli U1 U2 * pauli a0 b0) * τ *
          (pauli a0' b0' * (pauli U1 U2)ᴴ) * pauli E3 E4 := by
        simp only [Matrix.mul_assoc]
    _ = (traceChar F (U2 ⬝ᵥ a0 - b0 ⬝ᵥ U1) * traceChar F (b0' ⬝ᵥ (-U1) - (-U2) ⬝ᵥ a0')) •
          ((pauli E1 E2 * pauli a0 b0) * (pauli U1 U2 * (τ * (pauli U1 U2)ᴴ)) *
            (pauli a0' b0' * pauli E3 E4)) := by
        rw [hUA, hBU]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm]
    _ = _ := by
        rw [hEA, hBE]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        congr 1
        ring

end Assembly

section Core

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma supSupp_pauliSup' {X : Type} [Fintype X] [DecidableEq X] (a b a' b' : X → F) :
    supSupp (pauliSup a b a' b') = σSup ((a, b), (a', b')) :=
  supSupp_pauliSup ((a, b), (a', b'))

lemma mem_σSup {X : Type} [Fintype X] [DecidableEq X] (a b a' b' : X → F) (x : X) :
    x ∈ σSup ((a, b), (a', b')) ↔ (a x ≠ 0 ∨ b x ≠ 0) ∨ (a' x ≠ 0 ∨ b' x ≠ 0) := by
  simp [σSup, σOp]

lemma mem_union_of_σSup {L : Type} [Fintype L] [DecidableEq L] (e1 e2 e3 e4 : V → F)
    (a0 b0 a0' b0' : V ⊕ L → F) (v : V)
    (hv : (Sum.inl v : V ⊕ L) ∈ σSup ((Sum.elim e1 (0 : L → F) + a0, Sum.elim e2 0 + b0),
      (a0' + Sum.elim e3 0, b0' + Sum.elim e4 0))) :
    v ∈ σSup ((e1, e2), (e3, e4)) ∨ (Sum.inl v : V ⊕ L) ∈ σSup ((a0, b0), (a0', b0')) := by
  rw [mem_σSup] at hv
  rw [mem_σSup, mem_σSup]
  simp only [Pi.add_apply, Sum.elim_inl] at hv
  by_contra hn
  push Not at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨k1, k2⟩, k3, k4⟩ := hn
  rw [h1, h2, h3, h4, k1, k2, k3, k4] at hv
  simp at hv

lemma ft_core (D : EncodedCode F V K K') (Γ : Set (Op F K')) (lamIn lamRun : ℝ)
    (Q : Circuit F V V V Empty 1)
    (hin : Q.inE = Function.Embedding.refl V) (hout : Q.outE = Function.Embedding.refl V)
    (u1 u2 : V → F) (l1 l2 : K → F) (Ob : SupOp F K K)
    (hstep : ∀ ζ, Q.step 0 ζ = sandwich (pauli u1 u2) (pauli u1 u2)ᴴ)
    (hOb : Ob = sandwich (pauli l1 l2) (pauli l1 l2)ᴴ)
    (henc : ∀ (L : Type) [Fintype L] [DecidableEq L] (E : Set (Finset V)) (ρ : Op F (K ⊕ L))
      (γ : Op F K'),
      sandwich (pauli (Sum.elim u1 (0 : L → F)) (Sum.elim u2 0))
          (pauli (Sum.elim u1 (0 : L → F)) (Sum.elim u2 0))ᴴ
        ((⟨D, Γ, E⟩ : DecoratedCode F V K K').encodeExt L ρ γ) =
      (⟨D, Γ, E⟩ : DecoratedCode F V K K').encodeExt L
        (sandwich (pauli (Sum.elim l1 (0 : L → F)) (Sum.elim l2 0))
          (pauli (Sum.elim l1 (0 : L → F)) (Sum.elim l2 0))ᴴ ρ) γ)
    (ℓ : ℕ) (ρ : Op F (K ⊕ Fin ℓ)) (σ : Op F (V ⊕ Fin ℓ))
    (hσ : IsDev (extBad (atLeast (allSubsets V) lamIn) (Fin ℓ))
      ((⟨D, Γ, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encSet (Fin ℓ) {ρ}) σ)
    (Fa : Fin 1 → SupOp F V V)
    (hFa : IsAvoidingFault (badPow (atLeast (allSubsets V) lamRun) 1) Fa)
    (ζ : Empty → ℂ) :
    IsDev (extBad (atLeast (allSubsets V) (lamIn + lamRun)) (Fin ℓ))
      ((⟨D, Γ, atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K').encSet (Fin ℓ)
        (logicalImage {Ob} (Fin ℓ) ρ)) (Q.corruptedRun Fa ζ (Fin ℓ) σ) := by
  classical
  obtain ⟨m, αc, P', hP'pauli, hFa0, hidx⟩ := hFa
  -- the faults have small support
  have hPsmall : ∀ i, ((supSupp (P' 0 i)).card : ℝ) < lamRun := by
    intro i
    by_contra hc
    push Not at hc
    let idx : ∀ t : Fin 1, Fin (m t) := Fin.cases i (fun j => j.elim0)
    apply hidx idx ((supSupp (P' 0 i)).map
      ⟨fun y => (y, (0 : Fin 1)), fun _ _ h => (Prod.mk.inj h).1⟩)
    · simp only [badPow, Set.mem_iUnion, Set.mem_image]
      exact ⟨0, supSupp (P' 0 i), ⟨Set.mem_univ _, hc⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      simp only [faultSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
  rw [corruptedRun_one Q hin hout, hstep, tensorId_pauliSandwich', hFa0, tensorId_sum]
  set U := pauli (Sum.elim u1 (0 : Fin ℓ → F)) (Sum.elim u2 0) with hU
  let R : Op F (V ⊕ Fin ℓ) →ₗ[ℂ] Op F (V ⊕ Fin ℓ) :=
    (∑ i, αc 0 i • tensorId (P' 0 i) (Fin ℓ)) ∘ₗ sandwich U Uᴴ
  show R σ ∈ _
  have key : ∀ τ', IsPauliDev (extBad (atLeast (allSubsets V) lamIn) (Fin ℓ))
      ((⟨D, Γ, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encSet (Fin ℓ) {ρ}) τ' →
      R τ' ∈ Submodule.span ℂ {τ | IsPauliDev (extBad (atLeast (allSubsets V) (lamIn + lamRun))
        (Fin ℓ)) ((⟨D, Γ, atLeast (allSubsets V) (lamIn + lamRun)⟩ :
          DecoratedCode F V K K').encSet (Fin ℓ) (logicalImage {Ob} (Fin ℓ) ρ)) τ} := by
    rintro τ' ⟨τ, ⟨ρ0, hρ0, γ, hγ, rfl⟩, P, ⟨a0, b0, a0', b0', rfl⟩, hPav, c, rfl⟩
    rw [Set.mem_singleton_iff] at hρ0
    subst ρ0
    -- the deviation has small support on the code block
    have hPin : ((Finset.univ.filter fun v : V =>
        (Sum.inl v : V ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).card : ℝ) < lamIn := by
      by_contra hc
      push Not at hc
      apply hPav ((Finset.univ.filter fun v : V =>
        (Sum.inl v : V ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).map Function.Embedding.inl)
      · left
        exact ⟨_, ⟨Set.mem_univ _, hc⟩, rfl⟩
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.inl_apply] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        exact hv
    simp only [R, LinearMap.comp_apply, LinearMap.map_smul]
    apply Submodule.smul_mem
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.smul_apply]
    apply Submodule.smul_mem
    obtain ⟨e1, e2, e3, e4, he⟩ := hP'pauli 0 i
    have hsmall := hPsmall i
    rw [he] at hsmall ⊢
    rw [show pauliSup e1 e2 e3 e4 = sandwich (pauli e1 e2) (pauli e3 e4) from rfl,
      tensorId_pauliSandwich]
    obtain ⟨c', hc'⟩ := bracket (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) (Sum.elim e3 0)
      (Sum.elim e4 0) (Sum.elim u1 0) (Sum.elim u2 0) a0 b0 a0' b0'
      ((⟨D, Γ, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encodeExt (Fin ℓ) ρ γ)
    apply Submodule.subset_span
    refine ⟨_, ⟨tensorId Ob (Fin ℓ) ρ, ⟨Ob, rfl, rfl⟩, γ, hγ, rfl⟩,
      pauliSup (Sum.elim e1 0 + a0) (Sum.elim e2 0 + b0) (a0' + Sum.elim e3 0)
        (b0' + Sum.elim e4 0), ⟨_, _, _, _, rfl⟩, ?_, c', ?_⟩
    · -- support of the output Pauli
      rw [supSupp_pauliSup']
      rintro e he hsub
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, _⟩
      · have hcard : lamIn + lamRun ≤ (e0.card : ℝ) := he0.2
        have hsub' : e0 ⊆ supSupp (pauliSup e1 e2 e3 e4) ∪ (Finset.univ.filter fun v : V =>
            (Sum.inl v : V ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')) := by
          intro v hv
          have hv' := hsub (Finset.mem_map_of_mem Function.Embedding.inl hv)
          rw [Function.Embedding.inl_apply] at hv'
          rw [Finset.mem_union, Finset.mem_filter, supSupp_pauliSup', supSupp_pauliSup']
          rcases mem_union_of_σSup e1 e2 e3 e4 a0 b0 a0' b0' v hv' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨Finset.mem_univ _, h⟩
        have hc1 := Finset.card_le_card hsub'
        have hc2 := Finset.card_union_le (supSupp (pauliSup e1 e2 e3 e4))
          (Finset.univ.filter fun v : V =>
            (Sum.inl v : V ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0'))
        have : (e0.card : ℝ) ≤ (supSupp (pauliSup e1 e2 e3 e4)).card +
            (Finset.univ.filter fun v : V =>
              (Sum.inl v : V ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).card := by
          exact_mod_cast hc1.trans hc2
        linarith
      · exact he0
    · -- the equation
      have hτ : sandwich U Uᴴ
          ((⟨D, Γ, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encodeExt (Fin ℓ) ρ γ) =
          (⟨D, Γ, atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K').encodeExt
            (Fin ℓ) (tensorId Ob (Fin ℓ) ρ) γ := by
        rw [hU, henc, hOb, tensorId_pauliSandwich']
        rfl
      rw [← hτ]
      show pauli (Sum.elim e1 0) (Sum.elim e2 0) * ((U * ((pauli a0 b0 * (_ * pauli a0' b0')) *
        Uᴴ)) * pauli (Sum.elim e3 0) (Sum.elim e4 0)) = c' • (pauli (Sum.elim e1 0 + a0)
          (Sum.elim e2 0 + b0) * ((U * (_ * Uᴴ)) * pauli (a0' + Sum.elim e3 0) (b0' + Sum.elim e4 0)))
      exact hc'
  exact Submodule.span_induction (p := fun x _ => R x ∈ _) (fun x hx => key x hx)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hσ

end Core

section Final

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {V : Type} [Fintype V] [DecidableEq V]

lemma wellFormed_refl (gs : List (Gate F V Empty)) :
    (⟨Function.Embedding.refl V, Function.Embedding.refl V, fun _ ζ => layerSup gs ζ⟩ :
      Circuit F V V V Empty 1).IsWellFormed := by
  classical
  refine ⟨Nat.one_pos, fun ζ => ?_⟩
  have hS : IsEmpty {v // v ∉ Set.range (Function.Embedding.refl V)} :=
    ⟨fun v => v.2 ⟨v.1, rfl⟩⟩
  have htr : ∀ (B : Op F {v // v ∉ Set.range (Function.Embedding.refl V)}) z z',
      B z z' = Matrix.trace B := by
    intro B z z'
    rw [Matrix.trace, Fintype.sum_unique]
    simp only [Matrix.diag_apply]
    congr 1 <;> exact Subsingleton.elim _ _
  have hjoin : ∀ (A : Op F V) (B : Op F {v // v ∉ Set.range (Function.Embedding.refl V)}),
      joinOp (Function.Embedding.refl V) A B = Matrix.trace B • A := by
    intro A B
    ext y y'
    simp only [joinOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [htr B]
    rw [mul_comm]
    rfl
  refine ⟨fun v => (hS.false v).elim, layerSup gs ζ, fun A B => ?_⟩
  show layerSup gs ζ (joinOp (Function.Embedding.refl V) A B) = _
  rw [hjoin, hjoin, map_smul, Matrix.trace_smul]
  have h1 : Matrix.trace (initState (F := F)
      (fun v : {v // v ∉ Set.range (Function.Embedding.refl V)} => (hS.false v).elim)) = 1 := by
    rw [Matrix.trace, Fintype.sum_unique]
    simp [initState]
  rw [h1, smul_eq_mul, mul_one]

lemma pairwise_gates (f : V → Gate F V Empty) (hf : ∀ v, (f v).qudits = {v}) :
    ((Finset.univ : Finset V).toList.map f).Pairwise fun g h => Disjoint g.qudits h.qudits := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {v w} hvw => ?_) (Finset.nodup_toList _)
  rw [hf, hf, Finset.disjoint_singleton]
  exact hvw

end Final

end C513


namespace C514

open C513

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section BasisMap

variable {Y : Type} [Fintype Y] [DecidableEq Y]

lemma basisMapOp_apply' (f : (Y → F) → (Y → F)) (y x : Y → F) :
    basisMapOp f y x = if y = f x then 1 else 0 := rfl

lemma basisMapOp_mul (f g : (Y → F) → (Y → F)) :
    basisMapOp f * basisMapOp g = basisMapOp (f ∘ g) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (g x)]
  · simp [basisMapOp_apply']
  · intro z _ hz
    simp [basisMapOp_apply', hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma basisMapOp_conj_mul (f : (Y → F) → (Y → F)) (hf : Function.Injective f) :
    (basisMapOp f)ᴴ * basisMapOp f = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x'), Matrix.one_apply]
  · simp only [Matrix.conjTranspose_apply, basisMapOp_apply']
    by_cases h : x = x'
    · subst h
      simp
    · have : ¬ f x' = f x := fun h2 => h (hf h2).symm
      simp [this, h]
  · intro z _ hz
    simp [basisMapOp_apply', hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sandwich_basisMap_apply (φ : (Y → F) ≃ₗ[F] (Y → F)) (ρ : Op F Y) (y y' : Y → F) :
    sandwich (basisMapOp φ) (basisMapOp φ)ᴴ ρ y y' = ρ (φ.symm y) (φ.symm y') := by
  rw [sandwich_apply', Matrix.mul_apply, Finset.sum_eq_single (φ.symm y)]
  · rw [basisMapOp_apply', if_pos (by simp), one_mul, Matrix.mul_apply,
      Finset.sum_eq_single (φ.symm y')]
    · rw [Matrix.conjTranspose_apply, basisMapOp_apply', if_pos (by simp)]
      simp
    · intro w _ hw
      rw [Matrix.conjTranspose_apply, basisMapOp_apply', if_neg (fun h => hw (by rw [h]; simp)),
        star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [basisMapOp_apply', if_neg (fun h => hz (by rw [h]; simp)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The transpose-inverse of a linear automorphism, acting on `Z`-vectors. -/
noncomputable def dualMap (φ : (Y → F) ≃ₗ[F] (Y → F)) (b : Y → F) : Y → F :=
  fun y => b ⬝ᵥ φ.symm (Pi.single y 1)

lemma dualMap_dot (φ : (Y → F) ≃ₗ[F] (Y → F)) (b x : Y → F) :
    dualMap φ b ⬝ᵥ x = b ⬝ᵥ φ.symm x := by
  conv_rhs => rw [pi_eq_sum_univ x]
  rw [map_sum, dotProduct_sum]
  simp only [map_smul, dotProduct_smul, smul_eq_mul, dotProduct, dualMap]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [show (fun j => if y = j then (1 : F) else 0) = Pi.single y 1 from by
    funext j
    simp [Pi.single_apply, eq_comm]]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma conj_pauli (φ : (Y → F) ≃ₗ[F] (Y → F)) (c b : Y → F) :
    basisMapOp φ * pauli c b * (basisMapOp φ)ᴴ = pauli (φ c) (dualMap φ b) := by
  ext y x
  have h := sandwich_basisMap_apply φ (pauli c b) y x
  rw [sandwich_apply', ← Matrix.mul_assoc] at h
  rw [h, pauli_apply, pauli_apply, dualMap_dot]
  have : φ.symm y = φ.symm x + c ↔ y = x + φ c := by
    constructor
    · intro h2
      have := congrArg φ h2
      simpa using this
    · intro h2
      rw [h2, map_add]
      simp
  by_cases h2 : y = x + φ c
  · rw [if_pos (this.mpr h2), if_pos h2]
  · rw [if_neg (fun h3 => h2 (this.mp h3)), if_neg h2]

end BasisMap

section CXLayer

variable {V : Type} [Fintype V] [DecidableEq V]

def pairEmb (v : V) : Fin 2 ↪ (Σ _ : Fin 2, V) :=
  ⟨fun j => ⟨j, v⟩, fun i j h => by simpa using congrArg Sigma.fst h⟩

def cxAtF (a : F) (v : V) (x : (Σ _ : Fin 2, V) → F) : (Σ _ : Fin 2, V) → F :=
  Function.update x ⟨1, v⟩ (a * x ⟨0, v⟩ + x ⟨1, v⟩)

lemma range_pairEmb (v : V) (u : Σ _ : Fin 2, V) : u ∈ Set.range (pairEmb v) ↔ u.2 = v := by
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro h
    obtain ⟨j, w⟩ := u
    simp only at h
    subst h
    exact ⟨j, rfl⟩

lemma cx_cond_iff (a : F) (v : V) (y x : (Σ _ : Fin 2, V) → F) :
    ((y ⟨0, v⟩ = x ⟨0, v⟩ ∧ y ⟨1, v⟩ = a * x ⟨0, v⟩ + x ⟨1, v⟩) ∧
      ∀ u : Σ _ : Fin 2, V, u.2 ≠ v → y u = x u) ↔ y = cxAtF a v x := by
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    funext u
    obtain ⟨j, w⟩ := u
    by_cases hw : w = v
    · subst hw
      fin_cases j
      · simp only [cxAtF]
        rw [Function.update_of_ne (by simp)]
        exact h0
      · simp only [cxAtF]
        simp only [Fin.mk_one, Function.update_self]
        exact h1
    · simp only [cxAtF]
      rw [Function.update_of_ne (by simp [hw])]
      exact h2 ⟨j, w⟩ hw
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun u hu => ?_⟩
    · simp only [cxAtF]
      rw [Function.update_of_ne (by simp)]
    · simp [cxAtF]
    · simp only [cxAtF]
      rw [Function.update_of_ne]
      intro h
      apply hu
      rw [h]

lemma gateCX_apply' (a : F) (z w : Fin 2 → F) :
    gateCX a z w = if z 0 = w 0 ∧ z 1 = a * w 0 + w 1 then (1 : ℂ) else 0 := rfl

lemma sandwich_basisMap_sum {Y : Type} [Fintype Y] [DecidableEq Y] (f : (Y → F) → (Y → F))
    (ρ : Op F Y) (y y' : Y → F) :
    sandwich (basisMapOp f) (basisMapOp f)ᴴ ρ y y' =
      ∑ x, ∑ x', if y = f x ∧ y' = f x' then ρ x x' else 0 := by
  rw [sandwich_apply', Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp only [Matrix.conjTranspose_apply, basisMapOp_apply']
  by_cases h1 : y = f x <;> by_cases h2 : y' = f x' <;> simp [h1, h2]

lemma placeSup_gateCX (a : F) (v : V) :
    placeSup (pairEmb v) (sandwich (gateCX a) (gateCX a)ᴴ) =
      sandwich (basisMapOp (cxAtF a v)) (basisMapOp (cxAtF a v))ᴴ := by
  classical
  apply LinearMap.ext
  intro ρ
  ext y y'
  rw [sandwich_basisMap_sum]
  show (∑ x, ∑ x', liouville (sandwich (gateCX a) (gateCX a)ᴴ)
      (y ∘ pairEmb v, y' ∘ pairEmb v) (x ∘ pairEmb v, x' ∘ pairEmb v) *
      (if ∀ u, u ∉ Set.range (pairEmb v) → y u = x u ∧ y' u = x' u then 1 else 0) * ρ x x') = _
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [liouville_sandwich]
  simp only [Matrix.conjTranspose_apply, gateCX_apply']
  have he : ∀ z : (Σ _ : Fin 2, V) → F, ∀ j : Fin 2, (z ∘ pairEmb v) j = z ⟨j, v⟩ :=
    fun z j => rfl
  simp only [he]
  rw [ite_prod3]
  have hiff : ((y ⟨0, v⟩ = x ⟨0, v⟩ ∧ y ⟨1, v⟩ = a * x ⟨0, v⟩ + x ⟨1, v⟩) ∧
      (y' ⟨0, v⟩ = x' ⟨0, v⟩ ∧ y' ⟨1, v⟩ = a * x' ⟨0, v⟩ + x' ⟨1, v⟩) ∧
      (∀ u, u ∉ Set.range (pairEmb v) → y u = x u ∧ y' u = x' u)) ↔
      (y = cxAtF a v x ∧ y' = cxAtF a v x') := by
    rw [← cx_cond_iff, ← cx_cond_iff]
    simp only [range_pairEmb]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun u hu => (h3 u hu).1⟩, ⟨h2, fun u hu => (h3 u hu).2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨h1, h2, fun u hu => ⟨h3 u hu, h4 u hu⟩⟩
  by_cases hc : y = cxAtF a v x ∧ y' = cxAtF a v x'
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    simp
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

noncomputable def foldCX (a : F) (l : List V) : ((Σ _ : Fin 2, V) → F) → ((Σ _ : Fin 2, V) → F) :=
  l.foldr (fun v acc => cxAtF a v ∘ acc) id

lemma layerSup_CX (ζ : Empty → ℂ) (a : F) (l : List V) :
    layerSup (l.map fun v => (Gate.cx a (pairEmb v) : Gate F (Σ _ : Fin 2, V) Empty)) ζ =
      sandwich (basisMapOp (foldCX a l)) (basisMapOp (foldCX a l))ᴴ := by
  induction l with
  | nil =>
    apply LinearMap.ext
    intro ρ
    have h1 : basisMapOp (foldCX a ([] : List V)) = (1 : Op F (Σ _ : Fin 2, V)) := by
      ext y x
      simp [foldCX, basisMapOp_apply', Matrix.one_apply]
    rw [h1]
    simp [layerSup, sandwich_apply']
  | cons v l ih =>
    simp only [List.map_cons]
    show (Gate.cx a (pairEmb v) : Gate F (Σ _ : Fin 2, V) Empty).sup ζ ∘ₗ
      layerSup (l.map fun v => (Gate.cx a (pairEmb v) : Gate F (Σ _ : Fin 2, V) Empty)) ζ = _
    rw [ih]
    show placeSup (pairEmb v) (sandwich (gateCX a) (gateCX a)ᴴ) ∘ₗ _ = _
    rw [placeSup_gateCX, sandwich_comp, ← Matrix.conjTranspose_mul, basisMapOp_mul]
    rfl

lemma foldCX_apply (a : F) (l : List V) (hl : l.Nodup) (x : (Σ _ : Fin 2, V) → F)
    (p : Σ _ : Fin 2, V) :
    foldCX a l x p = if p.1 = 1 ∧ p.2 ∈ l then a * x ⟨0, p.2⟩ + x p else x p := by
  induction l generalizing p with
  | nil => simp [foldCX]
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2
    show cxAtF a v (foldCX a l x) p = _
    simp only [cxAtF]
    by_cases hp : p = ⟨1, v⟩
    · subst hp
      rw [Function.update_self, ih' ⟨0, v⟩, ih' ⟨1, v⟩]
      simp [hl.1]
    · rw [Function.update_of_ne hp, ih' p]
      obtain ⟨j, w⟩ := p
      have : (j = 1 ∧ w ∈ v :: l) ↔ (j = 1 ∧ w ∈ l) := by
        constructor
        · rintro ⟨hj, hw⟩
          refine ⟨hj, ?_⟩
          rcases List.mem_cons.mp hw with h | h
          · subst hj
            subst h
            exact absurd rfl hp
          · exact h
        · rintro ⟨hj, hw⟩
          exact ⟨hj, List.mem_cons_of_mem _ hw⟩
      simp only at this ⊢
      by_cases h2 : j = 1 ∧ w ∈ l
      · rw [if_pos h2, if_pos (this.mpr h2)]
      · rw [if_neg h2, if_neg (fun h => h2 (this.mp h))]

lemma foldCX_univ (a : F) : foldCX a ((Finset.univ : Finset V).toList) = cxMap a := by
  funext x p
  rw [foldCX_apply a _ (Finset.nodup_toList _)]
  simp [cxMap]

end CXLayer

section Union

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] {ι : Type} [Fintype ι] [DecidableEq ι]

def rs (i : ι) (w : (Σ _ : ι, V) → F) : V → F := fun v => w ⟨i, v⟩

def rsIn (i : ι) (x : ((Σ _ : ι, K) ⊕ (Σ _ : ι, K')) → F) : (K ⊕ K') → F :=
  x ∘ Sum.map (Sigma.mk (β := fun _ => K) i) (Sigma.mk (β := fun _ => K') i)

lemma dot_sigma (u w : (Σ _ : ι, V) → F) : u ⬝ᵥ w = ∑ i, rs i u ⬝ᵥ rs i w := by
  simp only [dotProduct, rs]
  exact Fintype.sum_sigma _

variable (Dd : DecoratedCode F V K K')

lemma u_mem_CX (w : (Σ _ : ι, V) → F) :
    w ∈ (unionCode fun _ : ι => Dd).CX ↔ ∀ i, rs i w ∈ Dd.CX := by
  simp only [unionCode, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
    LinearMap.pi_apply, LinearMap.funLeft_apply]
  rfl

lemma u_mem_CZ (w : (Σ _ : ι, V) → F) :
    w ∈ (unionCode fun _ : ι => Dd).CZ ↔ ∀ i, rs i w ∈ Dd.CZ := by
  simp only [unionCode, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
    LinearMap.pi_apply, LinearMap.funLeft_apply]
  rfl

lemma u_mem_dualCX (u : (Σ _ : ι, V) → F) :
    u ∈ dual (unionCode fun _ : ι => Dd).CX ↔ ∀ i, rs i u ∈ dual Dd.CX := by
  constructor
  · intro hu i c hc
    let w : (Σ _ : ι, V) → F := fun p => if p.1 = i then c p.2 else 0
    have hw : w ∈ (unionCode fun _ : ι => Dd).CX := by
      rw [u_mem_CX]
      intro j
      by_cases hj : j = i
      · subst hj
        have : rs j w = c := by
          funext v
          simp [rs, w]
        rw [this]
        exact hc
      · have : rs j w = 0 := by
          funext v
          simp [rs, w, hj]
        rw [this]
        exact Dd.CX.zero_mem
    have := hu w hw
    rw [dot_sigma, Finset.sum_eq_single i] at this
    · have h2 : rs i w = c := by
        funext v
        simp [rs, w]
      rw [h2] at this
      exact this
    · intro j _ hj
      have : rs j w = 0 := by
        funext v
        simp [rs, w, hj]
      rw [this, dotProduct_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro h w hw
    rw [dot_sigma]
    exact Finset.sum_eq_zero (fun j _ => h j (rs j w) ((u_mem_CX Dd w).mp hw j))

lemma u_mem_stab (s : (Σ _ : ι, V) → F) :
    s ∈ (unionCode fun _ : ι => Dd).stab ↔ ∀ i, rs i s ∈ Dd.stab := by
  show s ∈ (unionCode fun _ : ι => Dd).CZ ⊓ dual (unionCode fun _ : ι => Dd).CX ↔
    ∀ i, rs i s ∈ Dd.CZ ⊓ dual Dd.CX
  simp only [Submodule.mem_inf, u_mem_CZ, u_mem_dualCX]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma u_enc (x : ((Σ _ : ι, K) ⊕ (Σ _ : ι, K')) → F) (i : ι) :
    rs i ((unionCode fun _ : ι => Dd).enc x) = Dd.enc (rsIn i x) := rfl

lemma u_mem_sup (w : (Σ _ : ι, V) → F) :
    w ∈ (unionCode fun _ : ι => Dd).CZ ⊔ dual (unionCode fun _ : ι => Dd).CX ↔
      ∀ i, rs i w ∈ Dd.CZ ⊔ dual Dd.CX := by
  constructor
  · intro h i
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨rs i z, (u_mem_CZ Dd z).mp hz i, rs i d,
      (u_mem_dualCX Dd d).mp hd i, rfl⟩
  · intro h
    choose z hz d hd heq using fun i => Submodule.mem_sup.mp (h i)
    refine Submodule.mem_sup.mpr ⟨fun p => z p.1 p.2, (u_mem_CZ Dd _).mpr (fun i => hz i),
      fun p => d p.1 p.2, (u_mem_dualCX Dd _).mpr (fun i => hd i), ?_⟩
    funext p
    have := congrFun (heq p.1) p.2
    simpa [rs] using this

/-- Assemble per-copy inputs. -/
def asm (x : ι → (K ⊕ K') → F) : ((Σ _ : ι, K) ⊕ (Σ _ : ι, K')) → F :=
  Sum.elim (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr p.2))

lemma rsIn_asm (x : ι → (K ⊕ K') → F) (i : ι) : rsIn i (asm x) = x i := by
  funext z
  cases z <;> rfl

lemma mkQ_eq_iff (w w' : (Σ _ : ι, V) → F) :
    (unionCode fun _ : ι => Dd).stab.mkQ w = (unionCode fun _ : ι => Dd).stab.mkQ w' ↔
      ∀ i, Dd.stab.mkQ (rs i w) = Dd.stab.mkQ (rs i w') := by
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
  rw [u_mem_stab]
  rfl

lemma stab_le_sup : Dd.stab ≤ Dd.CZ ⊔ dual Dd.CX := le_trans inf_le_left le_sup_left

lemma unionCode_valid (hD : Dd.toEncodedCode.IsCSSEncoding) :
    (unionCode fun _ : ι => Dd).IsValid := by
  classical
  obtain ⟨hinj, hrange, hlog, hgauge⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- injectivity
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ i, Dd.toEncodedCode.encQ (rsIn i x) = 0 := by
      intro i
      have h1 : (unionCode fun _ : ι => Dd).stab.mkQ ((unionCode fun _ : ι => Dd).enc x) =
          (unionCode fun _ : ι => Dd).stab.mkQ 0 := by
        rw [map_zero]
        exact hx
      have := ((mkQ_eq_iff Dd _ _).mp h1) i
      rw [u_enc] at this
      show Dd.stab.mkQ (Dd.enc (rsIn i x)) = 0
      have h0 : rs i (0 : (Σ _ : ι, V) → F) = 0 := rfl
      rw [this, h0, map_zero]
    have h0 : ∀ i, rsIn i x = 0 := fun i => hinj (by rw [hx' i, map_zero])
    funext z
    cases z with
    | inl p => exact congrFun (h0 p.1) (Sum.inl p.2)
    | inr p => exact congrFun (h0 p.1) (Sum.inr p.2)
  · -- range
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(unionCode fun _ : ι => Dd).enc x, (u_mem_sup Dd _).mpr (fun i => ?_), rfl⟩
      rw [u_enc]
      have : Dd.toEncodedCode.encQ (rsIn i x) ∈
          (Dd.CZ ⊔ dual Dd.CX).map Dd.stab.mkQ := by
        rw [← hrange]
        exact ⟨_, rfl⟩
      obtain ⟨w, hw, hweq⟩ := this
      have hdiff : Dd.enc (rsIn i x) - w ∈ Dd.stab :=
        (Submodule.Quotient.eq _).mp hweq.symm
      have := Submodule.add_mem _ hw (stab_le_sup Dd hdiff)
      simpa using this
    · rintro ⟨w, hw, rfl⟩
      have hw' := (u_mem_sup Dd w).mp hw
      have hex : ∀ i, ∃ xi, Dd.toEncodedCode.encQ xi = Dd.stab.mkQ (rs i w) := by
        intro i
        have : Dd.stab.mkQ (rs i w) ∈ LinearMap.range Dd.toEncodedCode.encQ := by
          rw [hrange]
          exact ⟨_, hw' i, rfl⟩
        obtain ⟨xi, hxi⟩ := this
        exact ⟨xi, hxi⟩
      choose xs hxs using hex
      refine ⟨asm xs, ?_⟩
      show (unionCode fun _ : ι => Dd).stab.mkQ ((unionCode fun _ : ι => Dd).enc (asm xs)) =
        (unionCode fun _ : ι => Dd).stab.mkQ w
      rw [mkQ_eq_iff]
      intro i
      rw [u_enc, rsIn_asm]
      exact hxs i
  · -- logical part
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(unionCode fun _ : ι => Dd).enc (Sum.elim x 0), (u_mem_CZ Dd _).mpr (fun i => ?_),
        rfl⟩
      rw [u_enc]
      have hrs : rsIn i (Sum.elim x (0 : (Σ _ : ι, K') → F)) =
          Sum.elim (fun k => x ⟨i, k⟩) 0 := by
        funext z
        cases z <;> rfl
      rw [hrs]
      have : Dd.toEncodedCode.encQ (Sum.elim (fun k => x ⟨i, k⟩) 0) ∈
          (Dd.CZ.map Dd.stab.mkQ : Set _) := by
        rw [← hlog]
        exact ⟨_, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := this
      have hdiff : Dd.enc (Sum.elim (fun k => x ⟨i, k⟩) 0) - z ∈ Dd.stab :=
        (Submodule.Quotient.eq _).mp hzeq.symm
      have := Submodule.add_mem _ hz ((show Dd.stab ≤ Dd.CZ from inf_le_left) hdiff)
      simpa using this
    · rintro ⟨z, hz, rfl⟩
      have hz' := (u_mem_CZ Dd z).mp hz
      have hex : ∀ i, ∃ xi : K → F, Dd.toEncodedCode.encQ (Sum.elim xi 0) =
          Dd.stab.mkQ (rs i z) := by
        intro i
        have : Dd.stab.mkQ (rs i z) ∈ (Dd.CZ.map Dd.stab.mkQ : Set _) := ⟨_, hz' i, rfl⟩
        rw [← hlog] at this
        obtain ⟨xi, hxi⟩ := this
        exact ⟨xi, hxi⟩
      choose xs hxs using hex
      refine ⟨fun p => xs p.1 p.2, ?_⟩
      show (unionCode fun _ : ι => Dd).stab.mkQ
        ((unionCode fun _ : ι => Dd).enc (Sum.elim (fun p => xs p.1 p.2) 0)) =
        (unionCode fun _ : ι => Dd).stab.mkQ z
      rw [mkQ_eq_iff]
      intro i
      rw [u_enc]
      have hrs : rsIn i (Sum.elim (fun p : Σ _ : ι, K => xs p.1 p.2) (0 : (Σ _ : ι, K') → F)) =
          Sum.elim (xs i) 0 := by
        funext z
        cases z <;> rfl
      rw [hrs]
      exact hxs i
  · -- gauge part
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(unionCode fun _ : ι => Dd).enc (Sum.elim (0 : (Σ _ : ι, K) → F) y),
        (u_mem_dualCX Dd _).mpr (fun i => ?_), rfl⟩
      rw [u_enc]
      have hrs : rsIn i (Sum.elim (0 : (Σ _ : ι, K) → F) y) =
          Sum.elim (0 : K → F) (fun k => y ⟨i, k⟩) := by
        funext z
        cases z <;> rfl
      rw [hrs]
      have : Dd.toEncodedCode.encQ (Sum.elim (0 : K → F) (fun k => y ⟨i, k⟩)) ∈
          ((dual Dd.CX).map Dd.stab.mkQ : Set _) := by
        rw [← hgauge]
        exact ⟨_, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := this
      have hdiff : Dd.enc (Sum.elim (0 : K → F) (fun k => y ⟨i, k⟩)) - z ∈ Dd.stab :=
        (Submodule.Quotient.eq _).mp hzeq.symm
      have := Submodule.add_mem _ hz ((show Dd.stab ≤ dual Dd.CX from inf_le_right) hdiff)
      simpa using this
    · rintro ⟨z, hz, rfl⟩
      have hz' := (u_mem_dualCX Dd z).mp hz
      have hex : ∀ i, ∃ yi : K' → F, Dd.toEncodedCode.encQ (Sum.elim (0 : K → F) yi) =
          Dd.stab.mkQ (rs i z) := by
        intro i
        have : Dd.stab.mkQ (rs i z) ∈ ((dual Dd.CX).map Dd.stab.mkQ : Set _) :=
          ⟨_, hz' i, rfl⟩
        rw [← hgauge] at this
        obtain ⟨yi, hyi⟩ := this
        exact ⟨yi, hyi⟩
      choose ys hys using hex
      refine ⟨fun p => ys p.1 p.2, ?_⟩
      show (unionCode fun _ : ι => Dd).stab.mkQ
        ((unionCode fun _ : ι => Dd).enc (Sum.elim (0 : (Σ _ : ι, K) → F) (fun p => ys p.1 p.2))) =
        (unionCode fun _ : ι => Dd).stab.mkQ z
      rw [mkQ_eq_iff]
      intro i
      rw [u_enc]
      have hrs : rsIn i (Sum.elim (0 : (Σ _ : ι, K) → F) (fun p : Σ _ : ι, K' => ys p.1 p.2)) =
          Sum.elim (0 : K → F) (ys i) := by
        funext z
        cases z <;> rfl
      rw [hrs]
      exact hys i

end Union

section Equivs

/-- The linear automorphism `x ↦ (φ x_X, ψ x_Y)` of `F^{X ⊕ Y}`. -/
def sumEquiv {X Y : Type} (φ : (X → F) ≃ₗ[F] (X → F)) (ψ : (Y → F) ≃ₗ[F] (Y → F)) :
    ((X ⊕ Y) → F) ≃ₗ[F] ((X ⊕ Y) → F) where
  toFun x := Sum.elim (φ (x ∘ Sum.inl)) (ψ (x ∘ Sum.inr))
  invFun x := Sum.elim (φ.symm (x ∘ Sum.inl)) (ψ.symm (x ∘ Sum.inr))
  map_add' x y := by
    funext z
    cases z with
    | inl u =>
      show φ ((x + y) ∘ Sum.inl) u = φ (x ∘ Sum.inl) u + φ (y ∘ Sum.inl) u
      rw [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, map_add]
      rfl
    | inr u =>
      show ψ ((x + y) ∘ Sum.inr) u = ψ (x ∘ Sum.inr) u + ψ (y ∘ Sum.inr) u
      rw [show (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl, map_add]
      rfl
  map_smul' c x := by
    funext z
    cases z with
    | inl u =>
      show φ ((c • x) ∘ Sum.inl) u = c * φ (x ∘ Sum.inl) u
      rw [show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl, map_smul]
      rfl
    | inr u =>
      show ψ ((c • x) ∘ Sum.inr) u = c * ψ (x ∘ Sum.inr) u
      rw [show (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) from rfl, map_smul]
      rfl
  left_inv x := by
    funext z
    cases z <;> simp [Function.comp_def]
  right_inv x := by
    funext z
    cases z <;> simp [Function.comp_def]

lemma sumEquiv_apply {X Y : Type} (φ : (X → F) ≃ₗ[F] (X → F)) (ψ : (Y → F) ≃ₗ[F] (Y → F))
    (x : (X ⊕ Y) → F) : sumEquiv φ ψ x = Sum.elim (φ (x ∘ Sum.inl)) (ψ (x ∘ Sum.inr)) := rfl

lemma sumEquiv_symm_apply {X Y : Type} (φ : (X → F) ≃ₗ[F] (X → F)) (ψ : (Y → F) ≃ₗ[F] (Y → F))
    (x : (X ⊕ Y) → F) :
    (sumEquiv φ ψ).symm x = Sum.elim (φ.symm (x ∘ Sum.inl)) (ψ.symm (x ∘ Sum.inr)) := rfl

lemma cxMap_add {X : Type} (a : F) (x y : (Σ _ : Fin 2, X) → F) :
    cxMap a (x + y) = cxMap a x + cxMap a y := by
  funext p
  simp only [cxMap, Pi.add_apply]
  split_ifs <;> ring

lemma cxMap_smul {X : Type} (a c : F) (x : (Σ _ : Fin 2, X) → F) :
    cxMap a (c • x) = c • cxMap a x := by
  funext p
  simp only [cxMap, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma cxMap_neg_cancel {X : Type} (a : F) (x : (Σ _ : Fin 2, X) → F) :
    cxMap (-a) (cxMap a x) = x := by
  funext p
  obtain ⟨j, k⟩ := p
  simp only [cxMap]
  by_cases hj : j = 1
  · subst hj
    simp
  · simp [hj]

/-- `x ↦ CX^a x` as a linear automorphism. -/
def cxEquiv {X : Type} (a : F) : ((Σ _ : Fin 2, X) → F) ≃ₗ[F] ((Σ _ : Fin 2, X) → F) where
  toFun := cxMap a
  invFun := cxMap (-a)
  map_add' := cxMap_add a
  map_smul' := cxMap_smul a
  left_inv := cxMap_neg_cancel a
  right_inv x := by
    have := cxMap_neg_cancel (-a) x
    rwa [neg_neg] at this

lemma cxEquiv_apply {X : Type} (a : F) (x : (Σ _ : Fin 2, X) → F) : cxEquiv a x = cxMap a x := rfl

lemma cxEquiv_symm_apply {X : Type} (a : F) (x : (Σ _ : Fin 2, X) → F) :
    (cxEquiv a).symm x = cxMap (-a) x := rfl

lemma opSum_basisMap {X L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    (f : (X → F) → (X → F)) :
    opSum (basisMapOp f) (1 : Op F L) =
      basisMapOp (fun x : (X ⊕ L) → F => Sum.elim (f (x ∘ Sum.inl)) (x ∘ Sum.inr)) := by
  ext y x
  simp only [opSum, Matrix.of_apply, basisMapOp_apply', Matrix.one_apply]
  have : (y = Sum.elim (f (x ∘ Sum.inl)) (x ∘ Sum.inr)) ↔
      (y ∘ Sum.inl = f (x ∘ Sum.inl) ∧ y ∘ Sum.inr = x ∘ Sum.inr) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext z
      cases z with
      | inl u => exact congrFun h1 u
      | inr l => exact congrFun h2 l
  by_cases h1 : y ∘ Sum.inl = f (x ∘ Sum.inl) <;> by_cases h2 : y ∘ Sum.inr = x ∘ Sum.inr <;>
    simp [h1, h2, this]

end Equivs

section EncodeLin

variable {V0 K0 K0' : Type} [Fintype V0] [DecidableEq V0] [Fintype K0] [DecidableEq K0]
  [Fintype K0'] [DecidableEq K0'] {L : Type} [Fintype L] [DecidableEq L]

lemma encode_lin (Dd : DecoratedCode F V0 K0 K0') (φV : (V0 → F) ≃ₗ[F] (V0 → F))
    (φK : (K0 → F) ≃ₗ[F] (K0 → F)) (φG : (K0' → F) ≃ₗ[F] (K0' → F))
    (henc : ∀ x, Dd.enc (sumEquiv φK φG x) = φV (Dd.enc x))
    (hstab : ∀ s, φV s ∈ Dd.stab ↔ s ∈ Dd.stab)
    (ρ : Op F (K0 ⊕ L)) (γ : Op F K0') :
    sandwich (basisMapOp (sumEquiv φV (LinearEquiv.refl F (L → F))))
        (basisMapOp (sumEquiv φV (LinearEquiv.refl F (L → F))))ᴴ (Dd.encodeExt L ρ γ) =
      Dd.encodeExt L (sandwich (basisMapOp (sumEquiv φK (LinearEquiv.refl F (L → F))))
        (basisMapOp (sumEquiv φK (LinearEquiv.refl F (L → F))))ᴴ ρ)
        (sandwich (basisMapOp φG) (basisMapOp φG)ᴴ γ) := by
  set Ψ := sumEquiv (sumEquiv φK φG) (LinearEquiv.refl F (L → F)) with hΨ
  have hW : ∀ y x, Wm Dd L ((sumEquiv φV (LinearEquiv.refl F (L → F))).symm y) x =
      Wm Dd L y (Ψ x) := by
    intro y x
    simp only [Wm, Matrix.of_apply, EncodedCode.isometry]
    have h1 : ((sumEquiv φV (LinearEquiv.refl F (L → F))).symm y) ∘ Sum.inl =
        φV.symm (y ∘ Sum.inl) := rfl
    have h2 : ((sumEquiv φV (LinearEquiv.refl F (L → F))).symm y) ∘ Sum.inr = y ∘ Sum.inr := rfl
    have h3 : (Ψ x) ∘ Sum.inl = sumEquiv φK φG (x ∘ Sum.inl) := rfl
    have h4 : (Ψ x) ∘ Sum.inr = x ∘ Sum.inr := rfl
    rw [h1, h2, h3, h4, henc]
    have hc : (φV.symm (y ∘ Sum.inl) - Dd.enc (x ∘ Sum.inl) ∈ Dd.stab) ↔
        (y ∘ Sum.inl - φV (Dd.enc (x ∘ Sum.inl)) ∈ Dd.stab) := by
      rw [← hstab]
      simp
    by_cases h : φV.symm (y ∘ Sum.inl) - Dd.enc (x ∘ Sum.inl) ∈ Dd.stab
    · rw [if_pos h, if_pos (hc.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
  ext y y'
  rw [sandwich_basisMap_apply, encodeExt_apply, encodeExt_apply]
  simp only [hW]
  conv_rhs => rw [← Equiv.sum_comp Ψ.toEquiv]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp only [LinearEquiv.coe_toEquiv]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp Ψ.toEquiv]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [LinearEquiv.coe_toEquiv]
  congr 1
  have hreg : ∀ u, (sumEquiv φK (LinearEquiv.refl F (L → F))).symm (regOf (Ψ u)) = regOf u := by
    intro u
    have : regOf (Ψ u) = sumEquiv φK (LinearEquiv.refl F (L → F)) (regOf u) := by
      funext z
      cases z <;> rfl
    rw [this, LinearEquiv.symm_apply_apply]
  have hgauge : ∀ u, φG.symm (gaugeOf (Ψ u)) = gaugeOf u := by
    intro u
    have : gaugeOf (Ψ u) = φG (gaugeOf u) := rfl
    rw [this, LinearEquiv.symm_apply_apply]
  simp only [Gm, Matrix.of_apply, sandwich_basisMap_apply, hreg, hgauge]

end EncodeLin

section CXUnion

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma rsIn_cx0 (a : F) (x : ((Σ _ : Fin 2, K) ⊕ (Σ _ : Fin 2, K')) → F) :
    rsIn 0 (sumEquiv (cxEquiv a) (cxEquiv a) x) = rsIn 0 x := by
  funext z
  cases z <;> simp [rsIn, sumEquiv_apply, cxEquiv_apply, cxMap]

lemma rsIn_cx1 (a : F) (x : ((Σ _ : Fin 2, K) ⊕ (Σ _ : Fin 2, K')) → F) :
    rsIn 1 (sumEquiv (cxEquiv a) (cxEquiv a) x) = a • rsIn 0 x + rsIn 1 x := by
  funext z
  cases z <;> simp [rsIn, sumEquiv_apply, cxEquiv_apply, cxMap]

lemma u_enc_cx (Dd : DecoratedCode F V K K') (a : F)
    (x : ((Σ _ : Fin 2, K) ⊕ (Σ _ : Fin 2, K')) → F) :
    (unionCode fun _ : Fin 2 => Dd).enc (sumEquiv (cxEquiv a) (cxEquiv a) x) =
      cxEquiv a ((unionCode fun _ : Fin 2 => Dd).enc x) := by
  funext p
  obtain ⟨i, v⟩ := p
  have e := fun y i => congrFun (u_enc (ι := Fin 2) Dd y i) v
  simp only [rs] at e
  rw [cxEquiv_apply]
  simp only [cxMap]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, if_false]
    rw [e, e, rsIn_cx0]
  · simp only [Fin.mk_one, Fin.isValue, if_true]
    rw [e, e, e, rsIn_cx1, map_add, map_smul]
    rfl

lemma u_stab_cx (Dd : DecoratedCode F V K K') (a : F) (s : (Σ _ : Fin 2, V) → F) :
    cxEquiv a s ∈ (unionCode fun _ : Fin 2 => Dd).stab ↔
      s ∈ (unionCode fun _ : Fin 2 => Dd).stab := by
  have key : ∀ (a : F) (s : (Σ _ : Fin 2, V) → F), s ∈ (unionCode fun _ : Fin 2 => Dd).stab →
      cxMap a s ∈ (unionCode fun _ : Fin 2 => Dd).stab := by
    intro a s hs
    rw [u_mem_stab] at hs ⊢
    intro i
    fin_cases i
    · have : rs 0 (cxMap a s) = rs 0 s := by
        funext v
        simp [rs, cxMap]
      simp only [Fin.zero_eta]
      rw [this]
      exact hs 0
    · have : rs 1 (cxMap a s) = a • rs 0 s + rs 1 s := by
        funext v
        simp [rs, cxMap]
      simp only [Fin.mk_one]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hs 0)) (hs 1)
  constructor
  · intro h
    have := key (-a) _ h
    rwa [cxEquiv_apply, cxMap_neg_cancel] at this
  · intro h
    exact key a s h

lemma opPi_initState (g g' : (Σ _ : Fin 2, K') → F) :
    opPi (fun _ : Fin 2 => initState (F := F) (fun _ : K' => false)) g g' =
      if g = 0 ∧ g' = 0 then 1 else 0 := by
  classical
  simp only [opPi, initState, Matrix.of_apply, Bool.false_eq_true, if_false]
  by_cases h : g = 0 ∧ g' = 0
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ p : Σ _ : Fin 2, K', ¬ (g p = 0 ∧ g' p = 0) := by
      by_contra hc
      push Not at hc
      apply h
      exact ⟨funext fun p => (hc p).1, funext fun p => (hc p).2⟩
    obtain ⟨p, hp⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply Finset.prod_eq_zero (Finset.mem_univ p.2)
    rw [if_neg hp]

lemma gauge_inv (a : F) :
    sandwich (basisMapOp (cxEquiv (X := K') a)) (basisMapOp (cxEquiv (X := K') a))ᴴ
        (opPi (fun _ : Fin 2 => initState (F := F) (fun _ : K' => false))) =
      opPi (fun _ : Fin 2 => initState (F := F) (fun _ : K' => false)) := by
  ext g g'
  rw [sandwich_basisMap_apply, opPi_initState, opPi_initState]
  simp only [LinearEquiv.map_eq_zero_iff]

lemma tensorId_cx {X : Type} [Fintype X] [DecidableEq X] {L : Type} [Fintype L] [DecidableEq L]
    (a : F) :
    tensorId (sandwich (basisMapOp (cxMap (K := X) a)) (basisMapOp (cxMap (K := X) a))ᴴ) L =
      sandwich (basisMapOp (sumEquiv (cxEquiv (X := X) a) (LinearEquiv.refl F (L → F))))
        (basisMapOp (sumEquiv (cxEquiv (X := X) a) (LinearEquiv.refl F (L → F))))ᴴ := by
  rw [tensorId_sandwich, opSum_conjTranspose, opSum_basisMap]
  rfl

lemma encode_cx (D : EncodedCode F V K K') (Γ : Set (Op F K')) (E E' : Set (Finset V)) (a : F)
    {L : Type} [Fintype L] [DecidableEq L] (ρ : Op F ((Σ _ : Fin 2, K) ⊕ L)) :
    sandwich (basisMapOp (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))))
        (basisMapOp (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))))ᴴ
        ((unionCode fun _ : Fin 2 => (⟨D, Γ, E⟩ : DecoratedCode F V K K')).encodeExt L ρ
          (opPi (fun _ : Fin 2 => initState (F := F) (fun _ : K' => false)))) =
      (unionCode fun _ : Fin 2 => (⟨D, Γ, E'⟩ : DecoratedCode F V K K')).encodeExt L
        (tensorId (transversalCX a) L ρ)
        (opPi (fun _ : Fin 2 => initState (F := F) (fun _ : K' => false))) := by
  rw [encode_lin _ (cxEquiv a) (cxEquiv a) (cxEquiv a) (u_enc_cx _ a) (u_stab_cx _ a), gauge_inv]
  unfold transversalCX
  rw [tensorId_cx]
  rfl

end CXUnion

section CoreCX

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] {L : Type} [Fintype L] [DecidableEq L]

lemma Φ_zero (a : F) (c : ((Σ _ : Fin 2, V) ⊕ L) → F) (v : V)
    (h0 : c (Sum.inl ⟨0, v⟩) = 0) (h1 : c (Sum.inl ⟨1, v⟩) = 0) (j : Fin 2) :
    sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F)) c (Sum.inl ⟨j, v⟩) = 0 := by
  show cxMap a (c ∘ Sum.inl) ⟨j, v⟩ = 0
  simp only [cxMap, Function.comp_apply]
  fin_cases j
  · simp [h0]
  · simp [h0, h1]

lemma dualΦ_zero (a : F) (b : ((Σ _ : Fin 2, V) ⊕ L) → F) (v : V)
    (h0 : b (Sum.inl ⟨0, v⟩) = 0) (h1 : b (Sum.inl ⟨1, v⟩) = 0) (j : Fin 2) :
    dualMap (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))) b
      (Sum.inl ⟨j, v⟩) = 0 := by
  classical
  unfold dualMap
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z = Sum.inl ⟨0, v⟩ ∨ z = Sum.inl ⟨1, v⟩
  · rcases hz with rfl | rfl
    · rw [h0, zero_mul]
    · rw [h1, zero_mul]
  · push Not at hz
    have hw : (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))).symm
        (Pi.single (Sum.inl ⟨j, v⟩) 1) z = 0 := by
      rw [sumEquiv_symm_apply]
      cases z with
      | inr l => simp
      | inl p =>
        obtain ⟨i, u⟩ := p
        have hu : u ≠ v := by
          intro huv
          subst huv
          fin_cases i
          · exact hz.1 rfl
          · exact hz.2 rfl
        simp only [Sum.elim_inl, cxEquiv_symm_apply, cxMap, Function.comp_apply]
        have hs : ∀ k : Fin 2, (Pi.single (Sum.inl ⟨j, v⟩) (1 : F) :
            ((Σ _ : Fin 2, V) ⊕ L) → F) (Sum.inl ⟨k, u⟩) = 0 := by
          intro k
          rw [Pi.single_apply, if_neg]
          intro h
          apply hu
          have := Sum.inl.inj h
          exact congrArg Sigma.snd this
        split_ifs <;> simp [hs]
    rw [hw, mul_zero]

lemma mem_union_cx (a : F) (e1 e2 e3 e4 : (Σ _ : Fin 2, V) → F)
    (a0 b0 a0' b0' : ((Σ _ : Fin 2, V) ⊕ L) → F) (i : Fin 2) (v : V)
    (hv : (Sum.inl ⟨i, v⟩ : (Σ _ : Fin 2, V) ⊕ L) ∈ σSup
      ((Sum.elim e1 (0 : L → F) + sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F)) a0,
        Sum.elim e2 0 + dualMap (sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F))) b0),
       (sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F)) a0' + Sum.elim e3 0,
        dualMap (sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F))) b0' + Sum.elim e4 0))) :
    (⟨i, v⟩ : Σ _ : Fin 2, V) ∈ σSup ((e1, e2), (e3, e4)) ∨
      (Sum.inl ⟨0, v⟩ : (Σ _ : Fin 2, V) ⊕ L) ∈ σSup ((a0, b0), (a0', b0')) ∨
      (Sum.inl ⟨1, v⟩ : (Σ _ : Fin 2, V) ⊕ L) ∈ σSup ((a0, b0), (a0', b0')) := by
  rw [mem_σSup] at hv
  rw [mem_σSup, mem_σSup, mem_σSup]
  by_contra hn
  push Not at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨⟨k1, k2⟩, k3, k4⟩, ⟨⟨m1, m2⟩, m3, m4⟩⟩ := hn
  simp only [Pi.add_apply, Sum.elim_inl, h1, h2, h3, h4, zero_add, add_zero,
    Φ_zero a a0 v k1 m1, Φ_zero a a0' v k3 m3, dualΦ_zero a b0 v k2 m2,
    dualΦ_zero a b0' v k4 m4] at hv
  simp at hv

lemma bracket_cx (a : F) (E1 E2 E3 E4 a0 b0 a0' b0' : ((Σ _ : Fin 2, V) ⊕ L) → F)
    (τ : Op F ((Σ _ : Fin 2, V) ⊕ L)) : ∃ c : ℂ,
    pauli E1 E2 * ((basisMapOp (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))) *
      ((pauli a0 b0 * (τ * pauli a0' b0')) *
        (basisMapOp (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))))ᴴ)) *
      pauli E3 E4) =
    c • (pauli (E1 + sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F)) a0)
        (E2 + dualMap (sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F))) b0) *
      ((basisMapOp (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))) *
        (τ * (basisMapOp (sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F))))ᴴ)) *
      pauli (sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F)) a0' + E3)
        (dualMap (sumEquiv (cxEquiv a) (LinearEquiv.refl F (L → F))) b0' + E4))) := by
  set Φ := sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (L → F)) with hΦ
  set U := basisMapOp (Φ : ((Σ _ : Fin 2, V) ⊕ L → F) → ((Σ _ : Fin 2, V) ⊕ L → F)) with hU
  have hUU : Uᴴ * U = 1 := basisMapOp_conj_mul _ Φ.injective
  have hA := conj_pauli Φ a0 b0
  have hB := conj_pauli Φ a0' b0'
  have hsplit : U * ((pauli a0 b0 * (τ * pauli a0' b0')) * Uᴴ) =
      (U * pauli a0 b0 * Uᴴ) * (U * (τ * Uᴴ)) * (U * pauli a0' b0' * Uᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
  rw [hsplit, hA, hB]
  have hE := pauli_mul E1 E2 (Φ a0) (dualMap Φ b0)
  have hE' := pauli_mul (Φ a0') (dualMap Φ b0') E3 E4
  refine ⟨traceChar F (E2 ⬝ᵥ Φ a0) * traceChar F (dualMap Φ b0' ⬝ᵥ E3), ?_⟩
  calc pauli E1 E2 * (pauli (Φ a0) (dualMap Φ b0) * (U * (τ * Uᴴ)) *
        pauli (Φ a0') (dualMap Φ b0') * pauli E3 E4)
      = (pauli E1 E2 * pauli (Φ a0) (dualMap Φ b0)) * (U * (τ * Uᴴ)) *
          (pauli (Φ a0') (dualMap Φ b0') * pauli E3 E4) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hE, hE']
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        first
          | rfl
          | (rw [mul_comm])
          | (congr 1; ring)

end CoreCX

section FTCX

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma card_slice_le (S : Finset (Σ _ : Fin 2, V)) (i : Fin 2) :
    (Finset.univ.filter fun v : V => (⟨i, v⟩ : Σ _ : Fin 2, V) ∈ S).card ≤ S.card := by
  have : (Finset.univ.filter fun v : V => (⟨i, v⟩ : Σ _ : Fin 2, V) ∈ S).map
      (Function.Embedding.sigmaMk i) ⊆ S := by
    intro p hp
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.sigmaMk_apply] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact hv
  have h := Finset.card_le_card this
  rwa [Finset.card_map] at h

lemma ft_core_cx (D : EncodedCode F V K K') (lamIn lamRun : ℝ) (a : F)
    (Q : Circuit F (Σ _ : Fin 2, V) (Σ _ : Fin 2, V) (Σ _ : Fin 2, V) Empty 1)
    (hin : Q.inE = Function.Embedding.refl _) (hout : Q.outE = Function.Embedding.refl _)
    (hstep : ∀ ζ, Q.step 0 ζ = sandwich (basisMapOp (cxMap (K := V) a))
      (basisMapOp (cxMap (K := V) a))ᴴ)
    (ℓ : ℕ) (ρ : Op F ((Σ _ : Fin 2, K) ⊕ Fin ℓ)) (σ : Op F ((Σ _ : Fin 2, V) ⊕ Fin ℓ))
    (hσ : IsDev (extBad (unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K K')).E (Fin ℓ))
      ((unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K K')).encSet (Fin ℓ) {ρ}) σ)
    (Fa : Fin 1 → SupOp F (Σ _ : Fin 2, V) (Σ _ : Fin 2, V))
    (hFa : IsAvoidingFault (badPow (atLeast (allSubsets (Σ _ : Fin 2, V)) lamRun) 1) Fa)
    (ζ : Empty → ℂ) :
    IsDev (extBad (unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) (2 * lamIn + lamRun)⟩ :
          DecoratedCode F V K K')).E (Fin ℓ))
      ((unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) (2 * lamIn + lamRun)⟩ :
          DecoratedCode F V K K')).encSet (Fin ℓ) (logicalImage {transversalCX a} (Fin ℓ) ρ))
      (Q.corruptedRun Fa ζ (Fin ℓ) σ) := by
  classical
  obtain ⟨m, αc, P', hP'pauli, hFa0, hidx⟩ := hFa
  have hPsmall : ∀ i, ((supSupp (P' 0 i)).card : ℝ) < lamRun := by
    intro i
    by_contra hc
    push Not at hc
    let idx : ∀ t : Fin 1, Fin (m t) := Fin.cases i (fun j => j.elim0)
    apply hidx idx ((supSupp (P' 0 i)).map
      ⟨fun y => (y, (0 : Fin 1)), fun _ _ h => (Prod.mk.inj h).1⟩)
    · simp only [badPow, Set.mem_iUnion, Set.mem_image]
      exact ⟨0, supSupp (P' 0 i), ⟨Set.mem_univ _, hc⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      simp only [faultSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
  rw [corruptedRun_one Q hin hout, hstep, tensorId_cx, hFa0, tensorId_sum]
  set Φ := sumEquiv (cxEquiv (X := V) a) (LinearEquiv.refl F (Fin ℓ → F)) with hΦ
  set U := basisMapOp (Φ : ((Σ _ : Fin 2, V) ⊕ Fin ℓ → F) → ((Σ _ : Fin 2, V) ⊕ Fin ℓ → F))
    with hU
  let R : Op F ((Σ _ : Fin 2, V) ⊕ Fin ℓ) →ₗ[ℂ] Op F ((Σ _ : Fin 2, V) ⊕ Fin ℓ) :=
    (∑ i, αc 0 i • tensorId (P' 0 i) (Fin ℓ)) ∘ₗ sandwich U Uᴴ
  show R σ ∈ _
  have key : ∀ τ', IsPauliDev (extBad (unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K K')).E (Fin ℓ))
      ((unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K K')).encSet (Fin ℓ) {ρ}) τ' →
      R τ' ∈ Submodule.span ℂ {τ | IsPauliDev (extBad (unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) (2 * lamIn + lamRun)⟩ :
          DecoratedCode F V K K')).E (Fin ℓ))
      ((unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) (2 * lamIn + lamRun)⟩ :
          DecoratedCode F V K K')).encSet (Fin ℓ) (logicalImage {transversalCX a} (Fin ℓ) ρ)) τ} := by
    rintro τ' ⟨τ, ⟨ρ0, hρ0, γ, hγ, rfl⟩, P, ⟨a0, b0, a0', b0', rfl⟩, hPav, c, rfl⟩
    rw [Set.mem_singleton_iff] at hρ0
    subst ρ0
    obtain ⟨γs, hγs, rfl⟩ := hγ
    have hγs' : γs = fun _ => initState (fun _ => false) := by
      funext i
      exact hγs i
    subst hγs'
    -- the deviation has small support on each copy
    have hPin : ∀ j : Fin 2, ((Finset.univ.filter fun v : V =>
        (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).card : ℝ)
          < lamIn := by
      intro j
      by_contra hc
      push Not at hc
      apply hPav (((Finset.univ.filter fun v : V =>
        (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).map
          (Function.Embedding.sigmaMk j)).map Function.Embedding.inl)
      · left
        refine ⟨_, ?_, rfl⟩
        simp only [unionCode, badSigma, Set.mem_iUnion, Set.mem_image]
        exact ⟨j, _, ⟨Set.mem_univ _, hc⟩, rfl⟩
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.inl_apply, Function.Embedding.sigmaMk_apply] at hx
        obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
        exact hv
    simp only [R, LinearMap.comp_apply, LinearMap.map_smul]
    apply Submodule.smul_mem
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.smul_apply]
    apply Submodule.smul_mem
    obtain ⟨e1, e2, e3, e4, he⟩ := hP'pauli 0 i
    have hsmall := hPsmall i
    rw [he] at hsmall ⊢
    rw [show pauliSup e1 e2 e3 e4 = sandwich (pauli e1 e2) (pauli e3 e4) from rfl,
      tensorId_pauliSandwich]
    obtain ⟨c', hc'⟩ := bracket_cx a (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0)
      (Sum.elim e3 0) (Sum.elim e4 0) a0 b0 a0' b0'
      ((unionCode fun _ : Fin 2 =>
        (⟨D, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K K')).encodeExt (Fin ℓ) ρ
        (opPi fun _ : Fin 2 => initState (fun _ => false)))
    apply Submodule.subset_span
    refine ⟨_, ⟨tensorId (transversalCX a) (Fin ℓ) ρ, ⟨transversalCX a, rfl, rfl⟩,
      opPi (fun _ : Fin 2 => initState (fun _ => false)),
        ⟨fun _ => initState (fun _ => false), fun _ => rfl, rfl⟩, rfl⟩,
      pauliSup (Sum.elim e1 0 + Φ a0) (Sum.elim e2 0 + dualMap Φ b0) (Φ a0' + Sum.elim e3 0)
        (dualMap Φ b0' + Sum.elim e4 0), ⟨_, _, _, _, rfl⟩, ?_, c', ?_⟩
    · -- support
      rw [supSupp_pauliSup']
      rintro e he hsub
      rcases he with ⟨e1', he1', rfl⟩ | ⟨e0, he0, _⟩
      · simp only [unionCode, badSigma, Set.mem_iUnion, Set.mem_image] at he1'
        obtain ⟨k, e0, he0, rfl⟩ := he1'
        have hcard : 2 * lamIn + lamRun ≤ (e0.card : ℝ) := he0.2
        have hsub' : e0 ⊆ (Finset.univ.filter fun v : V =>
              (⟨k, v⟩ : Σ _ : Fin 2, V) ∈ supSupp (pauliSup e1 e2 e3 e4)) ∪
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨0, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')) ∪
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨1, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')) := by
          intro v hv
          have hv' := hsub (Finset.mem_map_of_mem Function.Embedding.inl
            (Finset.mem_map_of_mem (Function.Embedding.sigmaMk k) hv))
          simp only [Function.Embedding.inl_apply, Function.Embedding.sigmaMk_apply] at hv'
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            supSupp_pauliSup']
          rcases mem_union_cx a e1 e2 e3 e4 a0 b0 a0' b0' k v hv' with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        have hc1 := Finset.card_le_card hsub'
        have hc2 := Finset.card_union_le ((Finset.univ.filter fun v : V =>
              (⟨k, v⟩ : Σ _ : Fin 2, V) ∈ supSupp (pauliSup e1 e2 e3 e4)) ∪
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨0, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')))
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨1, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0'))
        have hc3 := Finset.card_union_le (Finset.univ.filter fun v : V =>
              (⟨k, v⟩ : Σ _ : Fin 2, V) ∈ supSupp (pauliSup e1 e2 e3 e4))
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨0, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0'))
        have hc4 := card_slice_le (supSupp (pauliSup e1 e2 e3 e4)) k
        have h0 := hPin 0
        have h1 := hPin 1
        have : (e0.card : ℝ) ≤ ((supSupp (pauliSup e1 e2 e3 e4)).card : ℝ) +
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨0, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).card +
            (Finset.univ.filter fun v : V =>
              (Sum.inl ⟨1, v⟩ : (Σ _ : Fin 2, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).card := by
          exact_mod_cast (hc1.trans (hc2.trans (Nat.add_le_add_right (hc3.trans
            (Nat.add_le_add_right hc4 _)) _)))
        linarith
      · exact he0
    · -- the equation
      have hτ := encode_cx D {initState (fun _ => false)} (atLeast (allSubsets V) lamIn)
        (atLeast (allSubsets V) (2 * lamIn + lamRun)) a (L := Fin ℓ) ρ
      rw [← hτ]
      exact hc'
  exact Submodule.span_induction (p := fun x _ => R x ∈ _) (fun x hx => key x hx)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hσ

end FTCX

section FinalCX

variable {V : Type} [Fintype V] [DecidableEq V]

lemma pairwise_cx (a : F) :
    ((Finset.univ : Finset V).toList.map fun v =>
      (Gate.cx a (pairEmb v) : Gate F (Σ _ : Fin 2, V) Empty)).Pairwise
        fun g h => Disjoint g.qudits h.qudits := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {v w} hvw => ?_) (Finset.nodup_toList _)
  show Disjoint (Finset.univ.map (pairEmb v)) (Finset.univ.map (pairEmb w))
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hp hq
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨j', hj'⟩ := hq
  apply hvw
  have := congrArg Sigma.snd hj'
  exact this.symm

end FinalCX

end C514


namespace C516

open C513 C514

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section UnionDep

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {ι : Type} [Fintype ι] [DecidableEq ι] {K' : ι → Type} [∀ i, Fintype (K' i)]
  [∀ i, DecidableEq (K' i)]

def rsInD (i : ι) (x : ((Σ _ : ι, K) ⊕ (Σ i, K' i)) → F) : (K ⊕ K' i) → F :=
  x ∘ Sum.map (Sigma.mk (β := fun _ => K) i) (Sigma.mk (β := K') i)

variable (DD : ∀ i, DecoratedCode F V K (K' i))

local notation "UC" => unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') DD

lemma ud_mem_CX (w : (Σ _ : ι, V) → F) : w ∈ (UC).CX ↔ ∀ i, rs i w ∈ (DD i).CX := by
  simp only [unionCode, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
    LinearMap.pi_apply, LinearMap.funLeft_apply]
  rfl

lemma ud_mem_CZ (w : (Σ _ : ι, V) → F) : w ∈ (UC).CZ ↔ ∀ i, rs i w ∈ (DD i).CZ := by
  simp only [unionCode, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
    LinearMap.pi_apply, LinearMap.funLeft_apply]
  rfl

lemma ud_mem_dualCX (u : (Σ _ : ι, V) → F) : u ∈ dual (UC).CX ↔ ∀ i, rs i u ∈ dual (DD i).CX := by
  constructor
  · intro hu i c hc
    let w : (Σ _ : ι, V) → F := fun p => if p.1 = i then c p.2 else 0
    have hw : w ∈ (UC).CX := by
      rw [ud_mem_CX]
      intro j
      by_cases hj : j = i
      · subst hj
        have : rs j w = c := by
          funext v
          simp [rs, w]
        rw [this]
        exact hc
      · have : rs j w = 0 := by
          funext v
          simp [rs, w, hj]
        rw [this]
        exact (DD j).CX.zero_mem
    have := hu w hw
    rw [dot_sigma, Finset.sum_eq_single i] at this
    · have h2 : rs i w = c := by
        funext v
        simp [rs, w]
      rw [h2] at this
      exact this
    · intro j _ hj
      have : rs j w = 0 := by
        funext v
        simp [rs, w, hj]
      rw [this, dotProduct_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro h w hw
    rw [dot_sigma]
    exact Finset.sum_eq_zero (fun j _ => h j (rs j w) ((ud_mem_CX DD w).mp hw j))

lemma ud_mem_stab (s : (Σ _ : ι, V) → F) : s ∈ (UC).stab ↔ ∀ i, rs i s ∈ (DD i).stab := by
  show s ∈ (UC).CZ ⊓ dual (UC).CX ↔ ∀ i, rs i s ∈ (DD i).CZ ⊓ dual (DD i).CX
  simp only [Submodule.mem_inf, ud_mem_CZ, ud_mem_dualCX]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma ud_enc (x : ((Σ _ : ι, K) ⊕ (Σ i, K' i)) → F) (i : ι) :
    rs i ((UC).enc x) = (DD i).enc (rsInD i x) := rfl

lemma ud_mem_sup (w : (Σ _ : ι, V) → F) :
    w ∈ (UC).CZ ⊔ dual (UC).CX ↔ ∀ i, rs i w ∈ (DD i).CZ ⊔ dual (DD i).CX := by
  constructor
  · intro h i
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨rs i z, (ud_mem_CZ DD z).mp hz i, rs i d,
      (ud_mem_dualCX DD d).mp hd i, rfl⟩
  · intro h
    choose z hz d hd heq using fun i => Submodule.mem_sup.mp (h i)
    refine Submodule.mem_sup.mpr ⟨fun p => z p.1 p.2, (ud_mem_CZ DD _).mpr (fun i => hz i),
      fun p => d p.1 p.2, (ud_mem_dualCX DD _).mpr (fun i => hd i), ?_⟩
    funext p
    have := congrFun (heq p.1) p.2
    simpa [rs] using this

def asmD (x : ∀ i, (K ⊕ K' i) → F) : ((Σ _ : ι, K) ⊕ (Σ i, K' i)) → F :=
  Sum.elim (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr p.2))

lemma rsInD_asmD (x : ∀ i, (K ⊕ K' i) → F) (i : ι) : rsInD i (asmD x) = x i := by
  funext z
  cases z <;> rfl

lemma ud_mkQ_eq_iff (w w' : (Σ _ : ι, V) → F) :
    (UC).stab.mkQ w = (UC).stab.mkQ w' ↔ ∀ i, (DD i).stab.mkQ (rs i w) = (DD i).stab.mkQ (rs i w') := by
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
  rw [ud_mem_stab]
  rfl

lemma unionCodeD_valid (hD : ∀ i, (DD i).toEncodedCode.IsCSSEncoding) : (UC).IsValid := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ i, (DD i).toEncodedCode.encQ (rsInD i x) = 0 := by
      intro i
      have h1 : (UC).stab.mkQ ((UC).enc x) = (UC).stab.mkQ 0 := by
        rw [map_zero]
        exact hx
      have := ((ud_mkQ_eq_iff DD _ _).mp h1) i
      rw [ud_enc] at this
      show (DD i).stab.mkQ ((DD i).enc (rsInD i x)) = 0
      have h0 : rs i (0 : (Σ _ : ι, V) → F) = 0 := rfl
      rw [this, h0, map_zero]
    have h0 : ∀ i, rsInD i x = 0 := fun i => (hD i).1 (by rw [hx' i, map_zero])
    funext z
    cases z with
    | inl p => exact congrFun (h0 p.1) (Sum.inl p.2)
    | inr p => exact congrFun (h0 p.1) (Sum.inr p.2)
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(UC).enc x, (ud_mem_sup DD _).mpr (fun i => ?_), rfl⟩
      rw [ud_enc]
      have : (DD i).toEncodedCode.encQ (rsInD i x) ∈
          ((DD i).CZ ⊔ dual (DD i).CX).map (DD i).stab.mkQ := by
        rw [← (hD i).2.1]
        exact ⟨_, rfl⟩
      obtain ⟨w, hw, hweq⟩ := this
      have hdiff : (DD i).enc (rsInD i x) - w ∈ (DD i).stab :=
        (Submodule.Quotient.eq _).mp hweq.symm
      have := Submodule.add_mem _ hw (stab_le_sup (DD i) hdiff)
      simpa using this
    · rintro ⟨w, hw, rfl⟩
      have hw' := (ud_mem_sup DD w).mp hw
      have hex : ∀ i, ∃ xi, (DD i).toEncodedCode.encQ xi = (DD i).stab.mkQ (rs i w) := by
        intro i
        have : (DD i).stab.mkQ (rs i w) ∈ LinearMap.range (DD i).toEncodedCode.encQ := by
          rw [(hD i).2.1]
          exact ⟨_, hw' i, rfl⟩
        obtain ⟨xi, hxi⟩ := this
        exact ⟨xi, hxi⟩
      choose xs hxs using hex
      refine ⟨asmD xs, ?_⟩
      show (UC).stab.mkQ ((UC).enc (asmD xs)) = (UC).stab.mkQ w
      rw [ud_mkQ_eq_iff]
      intro i
      rw [ud_enc, rsInD_asmD]
      exact hxs i
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(UC).enc (Sum.elim x 0), (ud_mem_CZ DD _).mpr (fun i => ?_), rfl⟩
      rw [ud_enc]
      have hrs : rsInD i (Sum.elim x (0 : (Σ i, K' i) → F)) =
          Sum.elim (fun k => x ⟨i, k⟩) 0 := by
        funext z
        cases z <;> rfl
      rw [hrs]
      have : (DD i).toEncodedCode.encQ (Sum.elim (fun k => x ⟨i, k⟩) 0) ∈
          ((DD i).CZ.map (DD i).stab.mkQ : Set _) := by
        rw [← (hD i).2.2.1]
        exact ⟨_, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := this
      have hdiff : (DD i).enc (Sum.elim (fun k => x ⟨i, k⟩) 0) - z ∈ (DD i).stab :=
        (Submodule.Quotient.eq _).mp hzeq.symm
      have := Submodule.add_mem _ hz ((show (DD i).stab ≤ (DD i).CZ from inf_le_left) hdiff)
      simpa using this
    · rintro ⟨z, hz, rfl⟩
      have hz' := (ud_mem_CZ DD z).mp hz
      have hex : ∀ i, ∃ xi : K → F, (DD i).toEncodedCode.encQ (Sum.elim xi 0) =
          (DD i).stab.mkQ (rs i z) := by
        intro i
        have : (DD i).stab.mkQ (rs i z) ∈ ((DD i).CZ.map (DD i).stab.mkQ : Set _) :=
          ⟨_, hz' i, rfl⟩
        rw [← (hD i).2.2.1] at this
        obtain ⟨xi, hxi⟩ := this
        exact ⟨xi, hxi⟩
      choose xs hxs using hex
      refine ⟨fun p => xs p.1 p.2, ?_⟩
      show (UC).stab.mkQ ((UC).enc (Sum.elim (fun p => xs p.1 p.2) 0)) = (UC).stab.mkQ z
      rw [ud_mkQ_eq_iff]
      intro i
      rw [ud_enc]
      have hrs : rsInD i (Sum.elim (fun p : Σ _ : ι, K => xs p.1 p.2) (0 : (Σ i, K' i) → F)) =
          Sum.elim (xs i) 0 := by
        funext z
        cases z <;> rfl
      rw [hrs]
      exact hxs i
  · ext q
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(UC).enc (Sum.elim (0 : (Σ _ : ι, K) → F) y),
        (ud_mem_dualCX DD _).mpr (fun i => ?_), rfl⟩
      rw [ud_enc]
      have hrs : rsInD i (Sum.elim (0 : (Σ _ : ι, K) → F) y) =
          Sum.elim (0 : K → F) (fun k => y ⟨i, k⟩) := by
        funext z
        cases z <;> rfl
      rw [hrs]
      have : (DD i).toEncodedCode.encQ (Sum.elim (0 : K → F) (fun k => y ⟨i, k⟩)) ∈
          ((dual (DD i).CX).map (DD i).stab.mkQ : Set _) := by
        rw [← (hD i).2.2.2]
        exact ⟨_, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := this
      have hdiff : (DD i).enc (Sum.elim (0 : K → F) (fun k => y ⟨i, k⟩)) - z ∈ (DD i).stab :=
        (Submodule.Quotient.eq _).mp hzeq.symm
      have := Submodule.add_mem _ hz
        ((show (DD i).stab ≤ dual (DD i).CX from inf_le_right) hdiff)
      simpa using this
    · rintro ⟨z, hz, rfl⟩
      have hz' := (ud_mem_dualCX DD z).mp hz
      have hex : ∀ i, ∃ yi : K' i → F, (DD i).toEncodedCode.encQ (Sum.elim (0 : K → F) yi) =
          (DD i).stab.mkQ (rs i z) := by
        intro i
        have : (DD i).stab.mkQ (rs i z) ∈ ((dual (DD i).CX).map (DD i).stab.mkQ : Set _) :=
          ⟨_, hz' i, rfl⟩
        rw [← (hD i).2.2.2] at this
        obtain ⟨yi, hyi⟩ := this
        exact ⟨yi, hyi⟩
      choose ys hys using hex
      refine ⟨fun p => ys p.1 p.2, ?_⟩
      show (UC).stab.mkQ ((UC).enc (Sum.elim (0 : (Σ _ : ι, K) → F) (fun p => ys p.1 p.2))) =
        (UC).stab.mkQ z
      rw [ud_mkQ_eq_iff]
      intro i
      rw [ud_enc]
      have hrs : rsInD i (Sum.elim (0 : (Σ _ : ι, K) → F) (fun p : Σ i, K' i => ys p.1 p.2)) =
          Sum.elim (0 : K → F) (ys i) := by
        funext z
        cases z <;> rfl
      rw [hrs]
      exact hys i

end UnionDep

section CCXLayer

variable {V : Type} [Fintype V] [DecidableEq V]

def tripleEmb (v : V) : Fin 3 ↪ (Σ _ : Fin 3, V) :=
  ⟨fun j => ⟨j, v⟩, fun i j h => by simpa using congrArg Sigma.fst h⟩

def ccxAtF (a : F) (v : V) (x : (Σ _ : Fin 3, V) → F) : (Σ _ : Fin 3, V) → F :=
  Function.update x ⟨2, v⟩ (a * x ⟨0, v⟩ * x ⟨1, v⟩ + x ⟨2, v⟩)

lemma range_tripleEmb (v : V) (u : Σ _ : Fin 3, V) : u ∈ Set.range (tripleEmb v) ↔ u.2 = v := by
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro h
    obtain ⟨j, w⟩ := u
    simp only at h
    subst h
    exact ⟨j, rfl⟩

lemma ccx_cond_iff (a : F) (v : V) (y x : (Σ _ : Fin 3, V) → F) :
    ((y ⟨0, v⟩ = x ⟨0, v⟩ ∧ y ⟨1, v⟩ = x ⟨1, v⟩ ∧
        y ⟨2, v⟩ = a * x ⟨0, v⟩ * x ⟨1, v⟩ + x ⟨2, v⟩) ∧
      ∀ u : Σ _ : Fin 3, V, u.2 ≠ v → y u = x u) ↔ y = ccxAtF a v x := by
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    funext u
    obtain ⟨j, w⟩ := u
    by_cases hw : w = v
    · subst hw
      fin_cases j
      · simp only [ccxAtF]
        rw [Function.update_of_ne (by simp)]
        exact h0
      · simp only [ccxAtF]
        rw [Function.update_of_ne (by simp)]
        exact h1
      · simp only [ccxAtF]
        simp only [Fin.reduceFinMk, Function.update_self]
        exact h2
    · simp only [ccxAtF]
      rw [Function.update_of_ne (by simp [hw])]
      exact h3 ⟨j, w⟩ hw
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
    · simp only [ccxAtF]
      rw [Function.update_of_ne (by simp)]
    · simp only [ccxAtF]
      rw [Function.update_of_ne (by simp)]
    · simp only [ccxAtF]
      rw [Function.update_self]
    · simp only [ccxAtF]
      rw [Function.update_of_ne]
      intro h
      apply hu
      rw [h]

lemma gateCCX_apply' (a : F) (z w : Fin 3 → F) :
    gateCCX a z w = if z 0 = w 0 ∧ z 1 = w 1 ∧ z 2 = a * w 0 * w 1 + w 2 then (1 : ℂ) else 0 :=
  rfl

lemma placeSup_gateCCX (a : F) (v : V) :
    placeSup (tripleEmb v) (sandwich (gateCCX a) (gateCCX a)ᴴ) =
      sandwich (basisMapOp (ccxAtF a v)) (basisMapOp (ccxAtF a v))ᴴ := by
  classical
  apply LinearMap.ext
  intro ρ
  ext y y'
  rw [sandwich_basisMap_sum]
  show (∑ x, ∑ x', liouville (sandwich (gateCCX a) (gateCCX a)ᴴ)
      (y ∘ tripleEmb v, y' ∘ tripleEmb v) (x ∘ tripleEmb v, x' ∘ tripleEmb v) *
      (if ∀ u, u ∉ Set.range (tripleEmb v) → y u = x u ∧ y' u = x' u then 1 else 0) * ρ x x') = _
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [liouville_sandwich]
  simp only [Matrix.conjTranspose_apply, gateCCX_apply']
  have he : ∀ z : (Σ _ : Fin 3, V) → F, ∀ j : Fin 3, (z ∘ tripleEmb v) j = z ⟨j, v⟩ :=
    fun z j => rfl
  simp only [he]
  rw [ite_prod3]
  have hiff : ((y ⟨0, v⟩ = x ⟨0, v⟩ ∧ y ⟨1, v⟩ = x ⟨1, v⟩ ∧
        y ⟨2, v⟩ = a * x ⟨0, v⟩ * x ⟨1, v⟩ + x ⟨2, v⟩) ∧
      (y' ⟨0, v⟩ = x' ⟨0, v⟩ ∧ y' ⟨1, v⟩ = x' ⟨1, v⟩ ∧
        y' ⟨2, v⟩ = a * x' ⟨0, v⟩ * x' ⟨1, v⟩ + x' ⟨2, v⟩) ∧
      (∀ u, u ∉ Set.range (tripleEmb v) → y u = x u ∧ y' u = x' u)) ↔
      (y = ccxAtF a v x ∧ y' = ccxAtF a v x') := by
    rw [← ccx_cond_iff, ← ccx_cond_iff]
    simp only [range_tripleEmb]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun u hu => (h3 u hu).1⟩, ⟨h2, fun u hu => (h3 u hu).2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨h1, h2, fun u hu => ⟨h3 u hu, h4 u hu⟩⟩
  by_cases hc : y = ccxAtF a v x ∧ y' = ccxAtF a v x'
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    simp
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

noncomputable def foldCCX (a : F) (l : List V) :
    ((Σ _ : Fin 3, V) → F) → ((Σ _ : Fin 3, V) → F) :=
  l.foldr (fun v acc => ccxAtF a v ∘ acc) id

lemma layerSup_CCX (ζ : Empty → ℂ) (a : F) (l : List V) :
    layerSup (l.map fun v => (Gate.ccx a (tripleEmb v) : Gate F (Σ _ : Fin 3, V) Empty)) ζ =
      sandwich (basisMapOp (foldCCX a l)) (basisMapOp (foldCCX a l))ᴴ := by
  induction l with
  | nil =>
    apply LinearMap.ext
    intro ρ
    have h1 : basisMapOp (foldCCX a ([] : List V)) = (1 : Op F (Σ _ : Fin 3, V)) := by
      ext y x
      simp [foldCCX, basisMapOp_apply', Matrix.one_apply]
    rw [h1]
    simp [layerSup, sandwich_apply']
  | cons v l ih =>
    simp only [List.map_cons]
    show (Gate.ccx a (tripleEmb v) : Gate F (Σ _ : Fin 3, V) Empty).sup ζ ∘ₗ
      layerSup (l.map fun v => (Gate.ccx a (tripleEmb v) : Gate F (Σ _ : Fin 3, V) Empty)) ζ = _
    rw [ih]
    show placeSup (tripleEmb v) (sandwich (gateCCX a) (gateCCX a)ᴴ) ∘ₗ _ = _
    rw [placeSup_gateCCX, sandwich_comp, ← Matrix.conjTranspose_mul, basisMapOp_mul]
    rfl

lemma foldCCX_apply (a : F) (l : List V) (hl : l.Nodup) (x : (Σ _ : Fin 3, V) → F)
    (p : Σ _ : Fin 3, V) :
    foldCCX a l x p = if p.1 = 2 ∧ p.2 ∈ l then a * x ⟨0, p.2⟩ * x ⟨1, p.2⟩ + x p else x p := by
  induction l generalizing p with
  | nil => simp [foldCCX]
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2
    show ccxAtF a v (foldCCX a l x) p = _
    simp only [ccxAtF]
    by_cases hp : p = ⟨2, v⟩
    · subst hp
      rw [Function.update_self, ih' ⟨0, v⟩, ih' ⟨1, v⟩, ih' ⟨2, v⟩]
      simp [hl.1]
    · rw [Function.update_of_ne hp, ih' p]
      obtain ⟨j, w⟩ := p
      have : (j = 2 ∧ w ∈ v :: l) ↔ (j = 2 ∧ w ∈ l) := by
        constructor
        · rintro ⟨hj, hw⟩
          refine ⟨hj, ?_⟩
          rcases List.mem_cons.mp hw with h | h
          · subst hj
            subst h
            exact absurd rfl hp
          · exact h
        · rintro ⟨hj, hw⟩
          exact ⟨hj, List.mem_cons_of_mem _ hw⟩
      simp only at this ⊢
      by_cases h2 : j = 2 ∧ w ∈ l
      · rw [if_pos h2, if_pos (this.mpr h2)]
      · rw [if_neg h2, if_neg (fun h => h2 (this.mp h))]

lemma foldCCX_univ (a : F) : foldCCX a ((Finset.univ : Finset V).toList) = ccxMap a := by
  funext x p
  rw [foldCCX_apply a _ (Finset.nodup_toList _)]
  simp [ccxMap]

lemma pairwise_ccx (a : F) :
    ((Finset.univ : Finset V).toList.map fun v =>
      (Gate.ccx a (tripleEmb v) : Gate F (Σ _ : Fin 3, V) Empty)).Pairwise
        fun g h => Disjoint g.qudits h.qudits := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {v w} hvw => ?_) (Finset.nodup_toList _)
  show Disjoint (Finset.univ.map (tripleEmb v)) (Finset.univ.map (tripleEmb w))
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hp hq
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨j', hj'⟩ := hq
  apply hvw
  have := congrArg Sigma.snd hj'
  exact this.symm

end CCXLayer

section EncodeCCX

lemma ccxMap_neg_cancel {X : Type} (a : F) (x : (Σ _ : Fin 3, X) → F) :
    ccxMap (-a) (ccxMap a x) = x := by
  funext p
  obtain ⟨j, k⟩ := p
  simp only [ccxMap]
  by_cases hj : j = 2
  · subst hj
    simp
  · simp [hj]

def ccxEquiv {X : Type} (a : F) : ((Σ _ : Fin 3, X) → F) ≃ ((Σ _ : Fin 3, X) → F) where
  toFun := ccxMap a
  invFun := ccxMap (-a)
  left_inv := ccxMap_neg_cancel a
  right_inv x := by
    have := ccxMap_neg_cancel (-a) x
    rwa [neg_neg] at this

/-- `x ↦ (f x_X, x_Y)` as an equivalence of basis labels. -/
def sumE {X Y : Type} (f : (X → F) ≃ (X → F)) : ((X ⊕ Y) → F) ≃ ((X ⊕ Y) → F) where
  toFun x := Sum.elim (f (x ∘ Sum.inl)) (x ∘ Sum.inr)
  invFun x := Sum.elim (f.symm (x ∘ Sum.inl)) (x ∘ Sum.inr)
  left_inv x := by
    funext z
    cases z <;> simp [Function.comp_def]
  right_inv x := by
    funext z
    cases z <;> simp [Function.comp_def]

lemma sandwich_basisMapE_apply {Y : Type} [Fintype Y] [DecidableEq Y] (φ : (Y → F) ≃ (Y → F))
    (ρ : Op F Y) (y y' : Y → F) :
    sandwich (basisMapOp φ) (basisMapOp φ)ᴴ ρ y y' = ρ (φ.symm y) (φ.symm y') := by
  rw [sandwich_apply', Matrix.mul_apply, Finset.sum_eq_single (φ.symm y)]
  · rw [basisMapOp_apply', if_pos (by simp), one_mul, Matrix.mul_apply,
      Finset.sum_eq_single (φ.symm y')]
    · rw [Matrix.conjTranspose_apply, basisMapOp_apply', if_pos (by simp)]
      simp
    · intro w _ hw
      rw [Matrix.conjTranspose_apply, basisMapOp_apply', if_neg (fun h => hw (by rw [h]; simp)),
        star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [basisMapOp_apply', if_neg (fun h => hz (by rw [h]; simp)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma basisMapOpE_conj_mul {Y : Type} [Fintype Y] [DecidableEq Y] (φ : (Y → F) ≃ (Y → F)) :
    (basisMapOp φ)ᴴ * basisMapOp φ = 1 := basisMapOp_conj_mul _ φ.injective

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
  {L : Type} [Fintype L] [DecidableEq L]

lemma opPi_initStateD (g g' : (Σ i, K' i) → F) :
    opPi (fun i : Fin 3 => initState (F := F) (fun _ : K' i => false)) g g' =
      if g = 0 ∧ g' = 0 then 1 else 0 := by
  classical
  simp only [opPi, initState, Matrix.of_apply, Bool.false_eq_true, if_false]
  by_cases h : g = 0 ∧ g' = 0
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ p : Σ i, K' i, ¬ (g p = 0 ∧ g' p = 0) := by
      by_contra hc
      push Not at hc
      apply h
      exact ⟨funext fun p => (hc p).1, funext fun p => (hc p).2⟩
    obtain ⟨p, hp⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply Finset.prod_eq_zero (Finset.mem_univ p.2)
    rw [if_neg hp]

lemma tensorId_ccx {X : Type} [Fintype X] [DecidableEq X] (a : F) :
    tensorId (sandwich (basisMapOp (ccxMap (K := X) a)) (basisMapOp (ccxMap (K := X) a))ᴴ) L =
      sandwich (basisMapOp (sumE (Y := L) (ccxEquiv (X := X) a)))
        (basisMapOp (sumE (Y := L) (ccxEquiv (X := X) a)))ᴴ := by
  rw [tensorId_sandwich, opSum_conjTranspose, opSum_basisMap]
  rfl

variable (D : ∀ i, EncodedCode F V K (K' i))

lemma W_ccx (Γ : ∀ i, Set (Op F (K' i))) (E : ∀ i, Set (Finset V))
    (h36 : IsMultiplicativeTriple (D 0) (D 1) (D 2)) (a : F)
    (y : ((Σ _ : Fin 3, V) ⊕ L) → F) (x : (((Σ _ : Fin 3, K) ⊕ (Σ i, K' i)) ⊕ L) → F)
    (hx : gaugeOf x = 0) :
    Wm (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
        fun i => (⟨D i, Γ i, E i⟩ : DecoratedCode F V K (K' i))) L
        ((sumE (ccxEquiv a)).symm y) x =
      Wm (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
        fun i => (⟨D i, Γ i, E i⟩ : DecoratedCode F V K (K' i))) L y
        (sumE (sumE (ccxEquiv a)) x) := by
  set DD := fun i => (⟨D i, Γ i, E i⟩ : DecoratedCode F V K (K' i)) with hDD
  simp only [Wm, Matrix.of_apply, EncodedCode.isometry]
  have h1 : ((sumE (Y := L) (ccxEquiv (X := V) a)).symm y) ∘ Sum.inl =
      ccxMap (-a) (y ∘ Sum.inl) := rfl
  have h2 : ((sumE (Y := L) (ccxEquiv (X := V) a)).symm y) ∘ Sum.inr = y ∘ Sum.inr := rfl
  have h3 : (sumE (sumE (ccxEquiv a)) x) ∘ Sum.inl = sumE (ccxEquiv a) (x ∘ Sum.inl) := rfl
  have h4 : (sumE (Y := L) (sumE (Y := Σ i, K' i) (ccxEquiv (X := K) a)) x) ∘ Sum.inr =
      x ∘ Sum.inr := rfl
  rw [h1, h2, h3, h4]
  congr 1
  -- the stabilizer conditions agree
  set Y := y ∘ Sum.inl with hY
  set X := x ∘ Sum.inl with hX
  have hXg : X ∘ Sum.inr = 0 := hx
  have hrs : ∀ i, rsInD i X = Sum.elim (fun k => X (Sum.inl ⟨i, k⟩)) 0 := by
    intro i
    funext z
    cases z with
    | inl k => rfl
    | inr k => exact congrFun hXg ⟨i, k⟩
  have hrs' : ∀ i, rsInD i (sumE (ccxEquiv a) X) =
      Sum.elim (fun k => ccxMap a (X ∘ Sum.inl) ⟨i, k⟩) 0 := by
    intro i
    funext z
    cases z with
    | inl k => rfl
    | inr k => exact congrFun hXg ⟨i, k⟩
  have key : (ccxMap (-a) Y - (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
        DD).enc X ∈ (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') DD).stab) ↔
      (Y - (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') DD).enc
        (sumE (ccxEquiv a) X) ∈
        (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') DD).stab) := by
    rw [ud_mem_stab, ud_mem_stab]
    have e0 : ∀ (i : Fin 3) (w : (Σ _ : Fin 3, V) → F) (z : ((Σ _ : Fin 3, K) ⊕ (Σ i, K' i)) → F),
        rs i (w - (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') DD).enc z) =
          rs i w - (DD i).enc (rsInD i z) := fun i w z => rfl
    simp only [e0, hrs, hrs']
    have c0 : rs 0 (ccxMap (-a) Y) = rs 0 Y := by funext v; simp [rs, ccxMap]
    have c1 : rs 1 (ccxMap (-a) Y) = rs 1 Y := by funext v; simp [rs, ccxMap]
    have c2 : rs 2 (ccxMap (-a) Y) = rs 2 Y - a • (rs 0 Y * rs 1 Y) := by
      funext v
      simp only [rs, ccxMap, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      simp
      ring
    have d0 : (fun k => ccxMap a (X ∘ Sum.inl) ⟨0, k⟩) = fun k => X (Sum.inl ⟨0, k⟩) := by
      funext k; simp [ccxMap]
    have d1 : (fun k => ccxMap a (X ∘ Sum.inl) ⟨1, k⟩) = fun k => X (Sum.inl ⟨1, k⟩) := by
      funext k; simp [ccxMap]
    have d2 : (fun k => ccxMap a (X ∘ Sum.inl) ⟨2, k⟩) =
        a • ((fun k => X (Sum.inl ⟨0, k⟩)) * (fun k => X (Sum.inl ⟨1, k⟩))) +
          (fun k => X (Sum.inl ⟨2, k⟩)) := by
      funext k
      simp [ccxMap]
      ring
    constructor
    · intro h i
      fin_cases i
      · have := h 0
        simp only [Fin.zero_eta] at this ⊢
        rw [c0] at this
        rw [d0]
        exact this
      · have := h 1
        simp only [Fin.mk_one] at this ⊢
        rw [c1] at this
        rw [d1]
        exact this
      · have h0 := h 0
        have h1 := h 1
        have h2 := h 2
        rw [c0] at h0
        rw [c1] at h1
        rw [c2] at h2
        simp only [Fin.reduceFinMk]
        rw [d2]
        have hm : rs 0 Y * rs 1 Y - (D 2).enc (Sum.elim ((fun k => X (Sum.inl ⟨0, k⟩)) *
            (fun k => X (Sum.inl ⟨1, k⟩))) 0) ∈ (D 2).stab := by
          have h := h36 (fun k => X (Sum.inl ⟨0, k⟩)) (fun k => X (Sum.inl ⟨1, k⟩))
            (rs 0 Y - (D 0).enc (Sum.elim (fun k => X (Sum.inl ⟨0, k⟩)) 0)) h0
            (rs 1 Y - (D 1).enc (Sum.elim (fun k => X (Sum.inl ⟨1, k⟩)) 0)) h1
          rwa [add_sub_cancel, add_sub_cancel] at h
        have hlin : (D 2).enc (Sum.elim (a • ((fun k => X (Sum.inl ⟨0, k⟩)) *
            (fun k => X (Sum.inl ⟨1, k⟩))) + (fun k => X (Sum.inl ⟨2, k⟩))) 0) =
            a • (D 2).enc (Sum.elim ((fun k => X (Sum.inl ⟨0, k⟩)) *
              (fun k => X (Sum.inl ⟨1, k⟩))) 0) + (D 2).enc (Sum.elim (fun k => X (Sum.inl ⟨2, k⟩)) 0) := by
          rw [← map_smul, ← map_add]
          congr 1
          funext z
          cases z <;> simp
        rw [hlin]
        have := Submodule.add_mem _ h2 (Submodule.smul_mem _ a hm)
        convert this using 1
        simp only [smul_sub]
        abel
    · intro h i
      fin_cases i
      · have := h 0
        simp only [Fin.zero_eta] at this ⊢
        rw [c0]
        rw [d0] at this
        exact this
      · have := h 1
        simp only [Fin.mk_one] at this ⊢
        rw [c1]
        rw [d1] at this
        exact this
      · have h0 := h 0
        have h1 := h 1
        have h2 := h 2
        try simp only [Fin.zero_eta] at h0
        try simp only [Fin.mk_one] at h1
        rw [d0] at h0
        rw [d1] at h1
        try simp only [Fin.reduceFinMk] at h2 ⊢
        rw [d2] at h2
        rw [c2]
        have hm : rs 0 Y * rs 1 Y - (D 2).enc (Sum.elim ((fun k => X (Sum.inl ⟨0, k⟩)) *
            (fun k => X (Sum.inl ⟨1, k⟩))) 0) ∈ (D 2).stab := by
          have h := h36 (fun k => X (Sum.inl ⟨0, k⟩)) (fun k => X (Sum.inl ⟨1, k⟩))
            (rs 0 Y - (D 0).enc (Sum.elim (fun k => X (Sum.inl ⟨0, k⟩)) 0)) h0
            (rs 1 Y - (D 1).enc (Sum.elim (fun k => X (Sum.inl ⟨1, k⟩)) 0)) h1
          rwa [add_sub_cancel, add_sub_cancel] at h
        have hlin : (D 2).enc (Sum.elim (a • ((fun k => X (Sum.inl ⟨0, k⟩)) *
            (fun k => X (Sum.inl ⟨1, k⟩))) + (fun k => X (Sum.inl ⟨2, k⟩))) 0) =
            a • (D 2).enc (Sum.elim ((fun k => X (Sum.inl ⟨0, k⟩)) *
              (fun k => X (Sum.inl ⟨1, k⟩))) 0) + (D 2).enc (Sum.elim (fun k => X (Sum.inl ⟨2, k⟩)) 0) := by
          rw [← map_smul, ← map_add]
          congr 1
          funext z
          cases z <;> simp
        rw [hlin] at h2
        have := Submodule.sub_mem _ h2 (Submodule.smul_mem _ a hm)
        convert this using 1
        simp only [smul_sub]
        abel
  by_cases hk : ccxMap (-a) Y - (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
        DD).enc X ∈ (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') DD).stab
  · rw [if_pos hk, if_pos (key.mp hk)]
  · rw [if_neg hk, if_neg (fun h => hk (key.mpr h))]

end EncodeCCX

section EncodeCCX2

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
  {L : Type} [Fintype L] [DecidableEq L]
  (D : ∀ i, EncodedCode F V K (K' i))

lemma encode_ccx (Γ Γ' : ∀ i, Set (Op F (K' i))) (E E' : ∀ i, Set (Finset V))
    (h36 : IsMultiplicativeTriple (D 0) (D 1) (D 2)) (a : F) (ρ : Op F ((Σ _ : Fin 3, K) ⊕ L)) :
    sandwich (basisMapOp (sumE (Y := L) (ccxEquiv (X := V) a)))
        (basisMapOp (sumE (Y := L) (ccxEquiv (X := V) a)))ᴴ
        ((unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
          fun i => (⟨D i, Γ i, E i⟩ : DecoratedCode F V K (K' i))).encodeExt L ρ
          (opPi fun i : Fin 3 => initState (F := F) (fun _ : K' i => false))) =
      (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
          fun i => (⟨D i, Γ' i, E' i⟩ : DecoratedCode F V K (K' i))).encodeExt L
        (tensorId (transversalCCX a) L ρ)
        (opPi fun i : Fin 3 => initState (F := F) (fun _ : K' i => false)) := by
  set UCi := unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K')
    fun i => (⟨D i, Γ i, E i⟩ : DecoratedCode F V K (K' i)) with hUCi
  set γ0 := opPi fun i : Fin 3 => initState (F := F) (fun _ : K' i => false) with hγ0
  set Ψ := sumE (Y := L) (sumE (Y := Σ i, K' i) (ccxEquiv (X := K) a)) with hΨ
  set Ξ := sumE (Y := L) (ccxEquiv (X := K) a) with hΞ
  have hG0 : ∀ x x', ¬ (gaugeOf x = 0 ∧ gaugeOf x' = 0) → Gm ρ γ0 x x' = 0 := by
    intro x x' h
    simp only [Gm, Matrix.of_apply, hγ0, opPi_initStateD, if_neg h, mul_zero]
  have hterm : ∀ y y' x x', Wm UCi L ((sumE (ccxEquiv a)).symm y) x * Gm ρ γ0 x x' *
      star (Wm UCi L ((sumE (ccxEquiv a)).symm y') x') =
      Wm UCi L y (Ψ x) * Gm ρ γ0 x x' * star (Wm UCi L y' (Ψ x')) := by
    intro y y' x x'
    by_cases hx : gaugeOf x = 0 ∧ gaugeOf x' = 0
    · rw [hUCi, W_ccx D Γ E h36 a y x hx.1, W_ccx D Γ E h36 a y' x' hx.2]
    · rw [hG0 x x' hx, mul_zero, zero_mul, mul_zero, zero_mul]
  have hGΨ : ∀ x x', Gm (tensorId (transversalCCX a) L ρ) γ0 (Ψ x) (Ψ x') = Gm ρ γ0 x x' := by
    intro x x'
    unfold transversalCCX
    rw [tensorId_ccx]
    simp only [Gm, Matrix.of_apply, sandwich_basisMapE_apply]
    have hr : ∀ u, regOf (Ψ u) = Ξ (regOf u) := by
      intro u
      funext z
      cases z <;> rfl
    have hg : ∀ u, gaugeOf (Ψ u) = gaugeOf u := fun u => rfl
    rw [hr, hr, hg, hg, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  ext y y'
  rw [sandwich_basisMapE_apply, encodeExt_apply, encodeExt_apply]
  simp only [Finset.sum_mul]
  simp only [hterm]
  conv_rhs => rw [← Equiv.sum_comp Ψ]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  conv_rhs => rw [← Equiv.sum_comp Ψ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hGΨ]
  rfl

end EncodeCCX2

section ConjSupp

variable {V : Type} [Fintype V] [DecidableEq V] {L : Type} [Fintype L] [DecidableEq L]

/-- The triple closure of a set of qudits of `(Σ _ : Fin 3, V) ⊕ L`. -/
def inT (S : Finset ((Σ _ : Fin 3, V) ⊕ L)) : ((Σ _ : Fin 3, V) ⊕ L) → Prop
  | Sum.inl p => ∃ j : Fin 3, (Sum.inl ⟨j, p.2⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ S
  | Sum.inr l => (Sum.inr l : (Σ _ : Fin 3, V) ⊕ L) ∈ S

open Classical in
noncomputable def triT (S : Finset ((Σ _ : Fin 3, V) ⊕ L)) : Finset ((Σ _ : Fin 3, V) ⊕ L) :=
  Finset.univ.filter (inT S)

lemma mem_triT_inl (S : Finset ((Σ _ : Fin 3, V) ⊕ L)) (j : Fin 3) (v : V) :
    (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ triT S ↔
      ∃ j' : Fin 3, (Sum.inl ⟨j', v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ S := by
  classical
  simp [triT, inT]

lemma mem_triT_inr (S : Finset ((Σ _ : Fin 3, V) ⊕ L)) (l : L) :
    (Sum.inr l : (Σ _ : Fin 3, V) ⊕ L) ∈ triT S ↔ (Sum.inr l : (Σ _ : Fin 3, V) ⊕ L) ∈ S := by
  classical
  simp [triT, inT]

lemma sub_triT (S : Finset ((Σ _ : Fin 3, V) ⊕ L)) : S ⊆ triT S := by
  intro u hu
  cases u with
  | inl p =>
    obtain ⟨j, v⟩ := p
    exact (mem_triT_inl S j v).mpr ⟨j, hu⟩
  | inr l => exact (mem_triT_inr S l).mpr hu

lemma Φinv_inl (a : F) (z : ((Σ _ : Fin 3, V) ⊕ L) → F) (j : Fin 3) (v : V) :
    (sumE (Y := L) (ccxEquiv (X := V) a)).symm z (Sum.inl ⟨j, v⟩) =
      if j = 2 then -a * z (Sum.inl ⟨0, v⟩) * z (Sum.inl ⟨1, v⟩) + z (Sum.inl ⟨j, v⟩)
      else z (Sum.inl ⟨j, v⟩) := rfl

lemma Φinv_inr (a : F) (z : ((Σ _ : Fin 3, V) ⊕ L) → F) (l : L) :
    (sumE (Y := L) (ccxEquiv (X := V) a)).symm z (Sum.inr l) = z (Sum.inr l) := rfl

lemma TL1 (a : F) (z w : ((Σ _ : Fin 3, V) ⊕ L) → F) (v : V)
    (h : ∀ j : Fin 3, z (Sum.inl ⟨j, v⟩) = w (Sum.inl ⟨j, v⟩)) (j : Fin 3) :
    (sumE (Y := L) (ccxEquiv (X := V) a)).symm z (Sum.inl ⟨j, v⟩) =
      (sumE (Y := L) (ccxEquiv (X := V) a)).symm w (Sum.inl ⟨j, v⟩) := by
  rw [Φinv_inl, Φinv_inl, h 0, h 1, h j]

lemma TL3 (a : F) (z w : ((Σ _ : Fin 3, V) ⊕ L) → F) (v : V)
    (h : ∀ j : Fin 3, (sumE (Y := L) (ccxEquiv (X := V) a)).symm z (Sum.inl ⟨j, v⟩) =
      (sumE (Y := L) (ccxEquiv (X := V) a)).symm w (Sum.inl ⟨j, v⟩)) (j : Fin 3) :
    z (Sum.inl ⟨j, v⟩) = w (Sum.inl ⟨j, v⟩) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Φinv_inl] at h0 h1 h2
  simp at h0 h1 h2
  fin_cases j
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk]
    rw [h0, h1] at h2
    exact add_left_cancel h2

lemma conj_supp (a : F) (a0 b0 : ((Σ _ : Fin 3, V) ⊕ L) → F) :
    OpSuppIn (basisMapOp (sumE (Y := L) (ccxEquiv (X := V) a)) * pauli a0 b0 *
      (basisMapOp (sumE (Y := L) (ccxEquiv (X := V) a)))ᴴ) (triT (σOp (a0, b0))) := by
  classical
  set Φ := sumE (Y := L) (ccxEquiv (X := V) a) with hΦ
  set T := triT (σOp (a0, b0)) with hT
  set M := basisMapOp Φ * pauli a0 b0 * (basisMapOp Φ)ᴴ with hM
  have hMapp : ∀ y x, M y x = pauli a0 b0 (Φ.symm y) (Φ.symm x) := by
    intro y x
    have := sandwich_basisMapE_apply Φ (pauli a0 b0) y x
    rw [sandwich_apply', ← Matrix.mul_assoc] at this
    exact this
  -- vanishing of `a0`, `b0` outside the triple closure
  have ha0 : ∀ u, u ∉ T → a0 u = 0 := by
    intro u hu
    by_contra h
    exact hu (sub_triT _ (by simp [σOp, h]))
  have hb0 : ∀ u, u ∉ T → b0 u = 0 := by
    intro u hu
    by_contra h
    exact hu (sub_triT _ (by simp [σOp, h]))
  have htri : ∀ (j j' : Fin 3) (v : V), (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ T ↔
      (Sum.inl ⟨j', v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ T := by
    intro j j' v
    rw [hT, mem_triT_inl, mem_triT_inl]
  refine ⟨Matrix.of fun yT xT => M (ext0 T yT) (ext0 T xT), ?_⟩
  ext y x
  simp only [splitOp, Matrix.of_apply, Matrix.one_apply]
  set y0 := ext0 T (fun s : T => y s) with hy0
  set x0 := ext0 T (fun s : T => x s) with hx0
  have hy0T : ∀ u, u ∈ T → y0 u = y u := fun u hu => by simp [hy0, ext0, hu]
  have hx0T : ∀ u, u ∈ T → x0 u = x u := fun u hu => by simp [hx0, ext0, hu]
  have hy0N : ∀ u, u ∉ T → y0 u = 0 := fun u hu => by simp [hy0, ext0, hu]
  have hx0N : ∀ u, u ∉ T → x0 u = 0 := fun u hu => by simp [hx0, ext0, hu]
  -- agreement of `Φ⁻¹` on the triple closure
  have hagT : ∀ (z z0 : ((Σ _ : Fin 3, V) ⊕ L) → F), (∀ u, u ∈ T → z0 u = z u) →
      ∀ u, u ∈ T → Φ.symm z0 u = Φ.symm z u := by
    intro z z0 hz u hu
    cases u with
    | inl p =>
      obtain ⟨j, v⟩ := p
      apply TL1
      intro j'
      exact hz _ ((htri j' j v).mpr hu)
    | inr l =>
      rw [Φinv_inr, Φinv_inr]
      exact hz _ hu
  by_cases hag : (fun s : {u // u ∉ T} => y s) = (fun s : {u // u ∉ T} => x s)
  · rw [if_pos hag, mul_one]
    have hag' : ∀ u, u ∉ T → y u = x u := fun u hu => congrFun hag ⟨u, hu⟩
    rw [hMapp, hMapp, pauli_apply, pauli_apply]
    have hcond : (Φ.symm y = Φ.symm x + a0) ↔ (Φ.symm y0 = Φ.symm x0 + a0) := by
      have key : ∀ u, ((Φ.symm y) u = (Φ.symm x) u + a0 u) ↔
          ((Φ.symm y0) u = (Φ.symm x0) u + a0 u) := by
        intro u
        by_cases hu : u ∈ T
        · rw [hagT y y0 hy0T u hu, hagT x x0 hx0T u hu]
        · rw [ha0 u hu, add_zero, add_zero]
          have e1 : (Φ.symm y) u = (Φ.symm x) u := by
            cases u with
            | inl p =>
              obtain ⟨j, v⟩ := p
              apply TL1
              intro j'
              exact hag' _ (fun h => hu ((htri j' j v).mp h))
            | inr l =>
              rw [Φinv_inr, Φinv_inr]
              exact hag' _ hu
          have e2 : (Φ.symm y0) u = (Φ.symm x0) u := by
            cases u with
            | inl p =>
              obtain ⟨j, v⟩ := p
              apply TL1
              intro j'
              have hn : (Sum.inl ⟨j', v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∉ T :=
                fun h => hu ((htri j' j v).mp h)
              rw [hy0N _ hn, hx0N _ hn]
            | inr l =>
              rw [Φinv_inr, Φinv_inr, hy0N _ hu, hx0N _ hu]
          exact ⟨fun _ => e2, fun _ => e1⟩
      constructor
      · intro h
        funext u
        exact (key u).mp (congrFun h u)
      · intro h
        funext u
        exact (key u).mpr (congrFun h u)
    have hdot : b0 ⬝ᵥ Φ.symm x = b0 ⬝ᵥ Φ.symm x0 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : u ∈ T
      · rw [hagT x x0 hx0T u hu]
      · rw [hb0 u hu, zero_mul, zero_mul]
    by_cases h1 : Φ.symm y = Φ.symm x + a0
    · rw [if_pos h1, if_pos (hcond.mp h1), hdot]
    · rw [if_neg h1, if_neg (fun h => h1 (hcond.mpr h))]
  · rw [if_neg hag, mul_zero]
    have : ∃ u, u ∉ T ∧ y u ≠ x u := by
      by_contra hc
      push Not at hc
      exact hag (funext fun s => hc s.1 s.2)
    obtain ⟨u, hu, hne⟩ := this
    rw [hMapp, pauli_apply, if_neg]
    intro h
    apply hne
    cases u with
    | inl p =>
      obtain ⟨j, v⟩ := p
      apply TL3 a y x v
      intro j'
      have hn : (Sum.inl ⟨j', v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∉ T := fun h' => hu ((htri j' j v).mp h')
      have := congrFun h (Sum.inl ⟨j', v⟩)
      rw [Pi.add_apply, ha0 _ hn, add_zero] at this
      exact this
    | inr l =>
      have := congrFun h (Sum.inr l)
      rw [Pi.add_apply, ha0 _ hu, add_zero, Φinv_inr, Φinv_inr] at this
      exact this

end ConjSupp

section FTCCX

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]

lemma card_slice3_le (S : Finset (Σ _ : Fin 3, V)) (i : Fin 3) :
    (Finset.univ.filter fun v : V => (⟨i, v⟩ : Σ _ : Fin 3, V) ∈ S).card ≤ S.card := by
  have : (Finset.univ.filter fun v : V => (⟨i, v⟩ : Σ _ : Fin 3, V) ∈ S).map
      (Function.Embedding.sigmaMk i) ⊆ S := by
    intro p hp
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.sigmaMk_apply] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact hv
  have h := Finset.card_le_card this
  rwa [Finset.card_map] at h

lemma mem_union_ccx {L : Type} [Fintype L] [DecidableEq L] (e1 e2 e3 e4 : (Σ _ : Fin 3, V) → F)
    (c d c' d' : ((Σ _ : Fin 3, V) ⊕ L) → F) (k : Fin 3) (v : V)
    (hv : (Sum.inl ⟨k, v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ σSup
      ((Sum.elim e1 (0 : L → F) + c, Sum.elim e2 0 + d), (c' + Sum.elim e3 0, d' + Sum.elim e4 0))) :
    (⟨k, v⟩ : Σ _ : Fin 3, V) ∈ σSup ((e1, e2), (e3, e4)) ∨
      (Sum.inl ⟨k, v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ σOp (c, d) ∨
      (Sum.inl ⟨k, v⟩ : (Σ _ : Fin 3, V) ⊕ L) ∈ σOp (c', d') := by
  rw [mem_σSup] at hv
  rw [mem_σSup]
  simp only [σOp, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Pi.add_apply, Sum.elim_inl] at hv
  by_contra hn
  push Not at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨k1, k2⟩, k3, k4⟩ := hn
  rw [h1, h2, h3, h4, k1, k2, k3, k4] at hv
  simp at hv

lemma ft_core_ccx (D : ∀ i, EncodedCode F V K (K' i)) (h36 : IsMultiplicativeTriple (D 0) (D 1) (D 2))
    (lamIn lamRun : ℝ) (a : F)
    (Q : Circuit F (Σ _ : Fin 3, V) (Σ _ : Fin 3, V) (Σ _ : Fin 3, V) Empty 1)
    (hin : Q.inE = Function.Embedding.refl _) (hout : Q.outE = Function.Embedding.refl _)
    (hstep : ∀ ζ, Q.step 0 ζ = sandwich (basisMapOp (ccxMap (K := V) a))
      (basisMapOp (ccxMap (K := V) a))ᴴ)
    (ℓ : ℕ) (ρ : Op F ((Σ _ : Fin 3, K) ⊕ Fin ℓ)) (σ : Op F ((Σ _ : Fin 3, V) ⊕ Fin ℓ))
    (hσ : IsDev (extBad (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K (K' i))).E (Fin ℓ))
      ((unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K (K' i))).encSet (Fin ℓ) {ρ}) σ)
    (Fa : Fin 1 → SupOp F (Σ _ : Fin 3, V) (Σ _ : Fin 3, V))
    (hFa : IsAvoidingFault (badPow (atLeast (allSubsets (Σ _ : Fin 3, V)) lamRun) 1) Fa)
    (ζ : Empty → ℂ) :
    IsDev (extBad (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
          DecoratedCode F V K (K' i))).E (Fin ℓ))
      ((unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
          DecoratedCode F V K (K' i))).encSet (Fin ℓ) (logicalImage {transversalCCX a} (Fin ℓ) ρ))
      (Q.corruptedRun Fa ζ (Fin ℓ) σ) := by
  classical
  obtain ⟨m, αc, P', hP'pauli, hFa0, hidx⟩ := hFa
  have hPsmall : ∀ i, ((supSupp (P' 0 i)).card : ℝ) < lamRun := by
    intro i
    by_contra hc
    push Not at hc
    let idx : ∀ t : Fin 1, Fin (m t) := Fin.cases i (fun j => j.elim0)
    apply hidx idx ((supSupp (P' 0 i)).map
      ⟨fun y => (y, (0 : Fin 1)), fun _ _ h => (Prod.mk.inj h).1⟩)
    · simp only [badPow, Set.mem_iUnion, Set.mem_image]
      exact ⟨0, supSupp (P' 0 i), ⟨Set.mem_univ _, hc⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      simp only [faultSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
  rw [corruptedRun_one Q hin hout, hstep, tensorId_ccx, hFa0, tensorId_sum]
  set Φ := sumE (Y := Fin ℓ) (ccxEquiv (X := V) a) with hΦ
  set U := basisMapOp (Φ : ((Σ _ : Fin 3, V) ⊕ Fin ℓ → F) → ((Σ _ : Fin 3, V) ⊕ Fin ℓ → F))
    with hU
  have hUU : Uᴴ * U = 1 := basisMapOpE_conj_mul Φ
  set Tgt := Submodule.span ℂ {τ | IsPauliDev (extBad (unionCode (W := fun _ => V)
        (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
          DecoratedCode F V K (K' i))).E (Fin ℓ))
      ((unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
          DecoratedCode F V K (K' i))).encSet (Fin ℓ) (logicalImage {transversalCCX a} (Fin ℓ) ρ)) τ}
    with hTgt
  let R : Op F ((Σ _ : Fin 3, V) ⊕ Fin ℓ) →ₗ[ℂ] Op F ((Σ _ : Fin 3, V) ⊕ Fin ℓ) :=
    (∑ i, αc 0 i • tensorId (P' 0 i) (Fin ℓ)) ∘ₗ sandwich U Uᴴ
  show R σ ∈ _
  have key : ∀ τ', IsPauliDev (extBad (unionCode (W := fun _ => V) (Kᵢ := fun _ => K)
        (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K (K' i))).E (Fin ℓ))
      ((unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
          DecoratedCode F V K (K' i))).encSet (Fin ℓ) {ρ}) τ' → R τ' ∈ Tgt := by
    rintro τ' ⟨τ, ⟨ρ0, hρ0, γ, hγ, rfl⟩, P, ⟨a0, b0, a0', b0', rfl⟩, hPav, c, rfl⟩
    rw [Set.mem_singleton_iff] at hρ0
    subst ρ0
    obtain ⟨γs, hγs, rfl⟩ := hγ
    have hγs' : γs = fun i => initState (fun _ : K' i => false) := by
      funext i
      exact hγs i
    subst hγs'
    have hPin : ∀ j : Fin 3, ((Finset.univ.filter fun v : V =>
        (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 3, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).card : ℝ)
          < lamIn := by
      intro j
      by_contra hc
      push Not at hc
      apply hPav (((Finset.univ.filter fun v : V =>
        (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 3, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')).map
          (Function.Embedding.sigmaMk j)).map Function.Embedding.inl)
      · left
        refine ⟨_, ?_, rfl⟩
        simp only [unionCode, badSigma, Set.mem_iUnion, Set.mem_image]
        exact ⟨j, _, ⟨Set.mem_univ _, hc⟩, rfl⟩
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.inl_apply, Function.Embedding.sigmaMk_apply] at hx
        obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
        exact hv
    have hτ := encode_ccx D (fun _ => {initState (fun _ => false)})
      (fun _ => {initState (fun _ => false)}) (fun _ => atLeast (allSubsets V) lamIn)
      (fun _ => atLeast (allSubsets V) (3 * lamIn + lamRun)) h36 a (L := Fin ℓ) ρ
    set τo := (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
          DecoratedCode F V K (K' i))).encodeExt (Fin ℓ) (tensorId (transversalCCX a) (Fin ℓ) ρ)
        (opPi fun i : Fin 3 => initState (F := F) (fun _ : K' i => false)) with hτo
    have hτo_mem : τo ∈ (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
        (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
          DecoratedCode F V K (K' i))).encSet (Fin ℓ) (logicalImage {transversalCCX a} (Fin ℓ) ρ) :=
      ⟨tensorId (transversalCCX a) (Fin ℓ) ρ, ⟨transversalCCX a, rfl, rfl⟩,
        opPi (fun i : Fin 3 => initState (fun _ => false)),
        ⟨fun i => initState (fun _ => false), fun _ => rfl, rfl⟩, rfl⟩
    simp only [R, LinearMap.comp_apply, LinearMap.map_smul]
    apply Submodule.smul_mem
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.smul_apply]
    apply Submodule.smul_mem
    obtain ⟨e1, e2, e3, e4, he⟩ := hP'pauli 0 i
    have hsmall := hPsmall i
    rw [he] at hsmall ⊢
    rw [show pauliSup e1 e2 e3 e4 = sandwich (pauli e1 e2) (pauli e3 e4) from rfl,
      tensorId_pauliSandwich]
    set TA := triT (σOp (a0, b0)) with hTA
    set TB := triT (σOp (a0', b0')) with hTB
    have hA := (opSuppIn_iff _ _).mp (conj_supp (L := Fin ℓ) a a0 b0)
    have hB := (opSuppIn_iff _ _).mp (conj_supp (L := Fin ℓ) a a0' b0')
    have hsplit : sandwich (pauli (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0))
        (pauli (Sum.elim e3 (0 : Fin ℓ → F)) (Sum.elim e4 0))
        (sandwich U Uᴴ (pauliSup a0 b0 a0' b0'
          ((unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
            (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
              DecoratedCode F V K (K' i))).encodeExt (Fin ℓ) ρ
            (opPi fun i : Fin 3 => initState (fun _ => false))))) =
        pauli (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) * (U * pauli a0 b0 * Uᴴ) * τo *
          (U * pauli a0' b0' * Uᴴ) * pauli (Sum.elim e3 (0 : Fin ℓ → F)) (Sum.elim e4 0) := by
      rw [← hτ]
      simp only [sandwich_apply', pauliSup, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hsplit]
    have base : ∀ c d c' d' : ((Σ _ : Fin 3, V) ⊕ Fin ℓ) → F, σOp (c, d) ⊆ TA →
        σOp (c', d') ⊆ TB →
        pauli (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) * pauli c d * τo * pauli c' d' *
          pauli (Sum.elim e3 (0 : Fin ℓ → F)) (Sum.elim e4 0) ∈ Tgt := by
      intro c d c' d' hcd hcd'
      have hE := pauli_mul (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) c d
      have hE' := pauli_mul c' d' (Sum.elim e3 (0 : Fin ℓ → F)) (Sum.elim e4 0)
      have heq : pauli (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) * pauli c d * τo *
          pauli c' d' * pauli (Sum.elim e3 (0 : Fin ℓ → F)) (Sum.elim e4 0) =
          (traceChar F (Sum.elim e2 (0 : Fin ℓ → F) ⬝ᵥ c) * traceChar F (d' ⬝ᵥ Sum.elim e3 0)) •
            pauliSup (Sum.elim e1 0 + c) (Sum.elim e2 0 + d) (c' + Sum.elim e3 0)
              (d' + Sum.elim e4 0) τo := by
        rw [hE, Matrix.mul_assoc _ (pauli c' d'), hE']
        simp only [pauliSup, sandwich_apply', Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          Matrix.mul_assoc]
        first
          | rfl
          | (rw [mul_comm])
          | (congr 1; ring)
      rw [heq]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨τo, hτo_mem, _, ⟨_, _, _, _, rfl⟩, ?_, 1, by rw [one_smul]⟩
      rw [supSupp_pauliSup']
      rintro e hee hsub
      rcases hee with ⟨e1', he1', rfl⟩ | ⟨e0, he0, _⟩
      · simp only [unionCode, badSigma, Set.mem_iUnion, Set.mem_image] at he1'
        obtain ⟨k, e0, he0, rfl⟩ := he1'
        have hcard : 3 * lamIn + lamRun ≤ (e0.card : ℝ) := he0.2
        set Bj := fun j : Fin 3 => (Finset.univ.filter fun v : V =>
          (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 3, V) ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')) with hBj
        set Ak := (Finset.univ.filter fun v : V =>
              (⟨k, v⟩ : Σ _ : Fin 3, V) ∈ supSupp (pauliSup e1 e2 e3 e4)) with hAk
        have hsub' : e0 ⊆ Ak ∪ Bj 0 ∪ Bj 1 ∪ Bj 2 := by
          intro v hv
          have hv' := hsub (Finset.mem_map_of_mem Function.Embedding.inl
            (Finset.mem_map_of_mem (Function.Embedding.sigmaMk k) hv))
          simp only [Function.Embedding.inl_apply, Function.Embedding.sigmaMk_apply] at hv'
          have hj : ∀ j : Fin 3, (Sum.inl ⟨j, v⟩ : (Σ _ : Fin 3, V) ⊕ Fin ℓ) ∈
              σSup ((a0, b0), (a0', b0')) → v ∈ Ak ∪ Bj 0 ∪ Bj 1 ∪ Bj 2 := by
            intro j hj
            have hj' : v ∈ Bj j := by
              simp only [hBj, Finset.mem_filter, Finset.mem_univ, true_and, supSupp_pauliSup']
              exact hj
            fin_cases j
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hj'))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hj')
            · exact Finset.mem_union_right _ hj'
          rcases mem_union_ccx e1 e2 e3 e4 c d c' d' k v hv' with h | h | h
          · apply Finset.mem_union_left
            apply Finset.mem_union_left
            apply Finset.mem_union_left
            simp only [hAk, Finset.mem_filter, Finset.mem_univ, true_and, supSupp_pauliSup']
            exact h
          · have h2 := hcd h
            rw [hTA, mem_triT_inl] at h2
            obtain ⟨j, hj2⟩ := h2
            exact hj j (Finset.mem_union_left _ hj2)
          · have h2 := hcd' h
            rw [hTB, mem_triT_inl] at h2
            obtain ⟨j, hj2⟩ := h2
            exact hj j (Finset.mem_union_right _ hj2)
        have hc1 := Finset.card_le_card hsub'
        have hu1 := Finset.card_union_le (Ak ∪ Bj 0 ∪ Bj 1) (Bj 2)
        have hu2 := Finset.card_union_le (Ak ∪ Bj 0) (Bj 1)
        have hu3 := Finset.card_union_le Ak (Bj 0)
        have hAk' : Ak.card ≤ (supSupp (pauliSup e1 e2 e3 e4)).card :=
          card_slice3_le (supSupp (pauliSup e1 e2 e3 e4)) k
        have h0 := hPin 0
        have h1 := hPin 1
        have h2 := hPin 2
        have : (e0.card : ℝ) ≤ ((supSupp (pauliSup e1 e2 e3 e4)).card : ℝ) + (Bj 0).card +
            (Bj 1).card + (Bj 2).card := by
          exact_mod_cast (hc1.trans (hu1.trans (Nat.add_le_add_right (hu2.trans
            (Nat.add_le_add_right (hu3.trans (Nat.add_le_add_right hAk' _)) _)) _)))
        simp only [hBj] at this
        linarith
      · exact he0
    have hbil : ∀ X ∈ Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F ((Σ _ : Fin 3, V) ⊕ Fin ℓ))) ''
        {P | σOp P ⊆ TA}), ∀ Y ∈ Submodule.span ℂ ((bOp : Module.Basis _ ℂ
          (Op F ((Σ _ : Fin 3, V) ⊕ Fin ℓ))) '' {P | σOp P ⊆ TB}),
        pauli (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) * X * τo * Y *
          pauli (Sum.elim e3 (0 : Fin ℓ → F)) (Sum.elim e4 0) ∈ Tgt := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem X hX =>
        obtain ⟨P1, hP1, rfl⟩ := hX
        intro Y hY
        induction hY using Submodule.span_induction with
        | mem Y hY =>
          obtain ⟨P2, hP2, rfl⟩ := hY
          rw [bOp_apply, bOp_apply]
          exact base P1.1 P1.2 P2.1 P2.2 hP1 hP2
        | zero => simp
        | add Y1 Y2 _ _ h1 h2 =>
          rw [Matrix.mul_add, Matrix.add_mul]
          exact Submodule.add_mem _ h1 h2
        | smul r Y _ h =>
          rw [Matrix.mul_smul, Matrix.smul_mul]
          exact Submodule.smul_mem _ r h
      | zero => intro Y _; simp
      | add X1 X2 _ _ h1 h2 =>
        intro Y hY
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
        exact Submodule.add_mem _ (h1 Y hY) (h2 Y hY)
      | smul r X _ h =>
        intro Y hY
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
        exact Submodule.smul_mem _ r (h Y hY)
    exact hbil _ hA _ hB
  exact Submodule.span_induction (p := fun x _ => R x ∈ _) (fun x hx => key x hx)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hσ

end FTCCX

end C516

open C513 C514 C516 in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    {K' : Fin 3 → Type} [∀ i, Fintype (K' i)] [∀ i, DecidableEq (K' i)]
    (D : ∀ i, EncodedCode F V K (K' i)) (hD : ∀ i, (D i).IsCSSEncoding)
    (h36 : IsMultiplicativeTriple (D 0) (D 1) (D 2))
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun) (a : F) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' (Σ _ : Fin 3, V) (Σ _ : Fin 3, V) M T),
      Q.UsesGateSet (IsCCXGateOf a) ∧ Fintype.card N' = 3 * Fintype.card V ∧ T = 1 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
          (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) lamIn⟩ :
            DecoratedCode F V K (K' i)))
        (unionCode (W := fun _ => V) (Kᵢ := fun _ => K) (K'ᵢ := K') fun i =>
          (⟨D i, {initState (fun _ => false)}, atLeast (allSubsets V) (3 * lamIn + lamRun)⟩ :
            DecoratedCode F V K (K' i)))
        {transversalCCX a} := by
  classical
  let gs : List (Gate F (Σ _ : Fin 3, V) Empty) :=
    (Finset.univ : Finset V).toList.map fun v => Gate.ccx a (tripleEmb v)
  let Q : Circuit F (Σ _ : Fin 3, V) (Σ _ : Fin 3, V) (Σ _ : Fin 3, V) Empty 1 :=
    ⟨Function.Embedding.refl _, Function.Embedding.refl _, fun _ ζ => layerSup gs ζ⟩
  have hstep : ∀ ζ, Q.step 0 ζ = sandwich (basisMapOp (ccxMap (K := V) a))
      (basisMapOp (ccxMap (K := V) a))ᴴ := by
    intro ζ
    show layerSup gs ζ = _
    rw [layerSup_CCX, foldCCX_univ]
  refine ⟨Σ _ : Fin 3, V, inferInstance, inferInstance, Empty, 1, Q, ?_, ?_, rfl,
    wellFormed_refl gs, unionCodeD_valid _ (fun i => hD i), unionCodeD_valid _ (fun i => hD i), ?_⟩
  · refine ⟨fun _ => gs, ?_, fun _ => pairwise_ccx a, fun _ _ => rfl, fun x => x.elim⟩
    intro t g hg
    simp only [gs, List.mem_map] at hg
    obtain ⟨v, _, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · simp [Fintype.card_sigma]
  · intro ℓ ρ σ hσ Fa hFa ζ
    exact ft_core_ccx D h36 lamIn lamRun a Q rfl rfl hstep ℓ ρ σ hσ Fa hFa ζ
