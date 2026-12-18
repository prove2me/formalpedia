-- Prove2me | solution 1 for AdvFTQC.CodeSwitching.lemma_5_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:12:32.142626+00:00
-- url     : https://prove2.me/submissions/9c01109f-4e29-4c6c-8d3e-c5bff4ae455b

import Mathlib
import Definitions.hex_1a.hex_30.Def_AdvFTQC_CodeSwitching_Qudits
import Definitions.hex_0b.hex_a5.Def_AdvFTQC_CodeSwitching_Codes
import Definitions.hex_74.hex_b1.Def_AdvFTQC_CodeSwitching_Circuits
import Definitions.hex_cd.hex_00.Def_AdvFTQC_CodeSwitching_GateSet
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps
import Definitions.hex_27.hex_3d.Def_AdvFTQC_CodeSwitching_DualEncoding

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


namespace C511

open C513

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section OpSumR

lemma sum_sumArrow {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Type} [AddCommMonoid M] (f : ((X ⊕ Y) → F) → M) :
    ∑ z, f z = ∑ z1 : X → F, ∑ z2 : Y → F, f (Sum.elim z1 z2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X Y F) _ _
    (fun z => by simp [Equiv.sumArrowEquivProdArrow])).trans rfl

/-- Rectangular tensor product of matrices indexed by basis labels. -/
def opSumR {X Y X' Y' : Type} (A : Matrix (X → F) (Y → F) ℂ) (B : Matrix (X' → F) (Y' → F) ℂ) :
    Matrix ((X ⊕ X') → F) ((Y ⊕ Y') → F) ℂ :=
  Matrix.of fun x y => A (x ∘ Sum.inl) (y ∘ Sum.inl) * B (x ∘ Sum.inr) (y ∘ Sum.inr)

lemma opSumR_mul {X Y Z X' Y' Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] (A : Matrix (X → F) (Y → F) ℂ) (B : Matrix (X' → F) (Y' → F) ℂ)
    (A' : Matrix (Y → F) (Z → F) ℂ) (B' : Matrix (Y' → F) (Z' → F) ℂ) :
    opSumR A B * opSumR A' B' = opSumR (A * A') (B * B') := by
  ext x z
  rw [Matrix.mul_apply, sum_sumArrow]
  simp only [opSumR, Matrix.of_apply, Matrix.mul_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun y1 _ => Finset.sum_congr rfl (fun y2 _ => ?_))
  ring

lemma opSumR_conjTranspose {X Y X' Y' : Type} (A : Matrix (X → F) (Y → F) ℂ)
    (B : Matrix (X' → F) (Y' → F) ℂ) : (opSumR A B)ᴴ = opSumR Aᴴ Bᴴ := by
  ext y x
  simp [opSumR, Matrix.conjTranspose_apply, mul_comm]

lemma opSumR_one {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] :
    opSumR (1 : Op F X) (1 : Op F X') = 1 := by
  ext y x
  simp only [opSumR, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · have : ¬ (y ∘ Sum.inl = x ∘ Sum.inl ∧ y ∘ Sum.inr = x ∘ Sum.inr) := by
      rintro ⟨h1, h2⟩
      apply h
      funext z
      cases z with
      | inl u => exact congrFun h1 u
      | inr u => exact congrFun h2 u
    by_cases h1 : y ∘ Sum.inl = x ∘ Sum.inl
    · rw [if_neg (fun h2 => this ⟨h1, h2⟩), if_neg h]
      simp
    · rw [if_neg h1, if_neg h]
      simp

lemma opSum_eq_opSumR {X Y : Type} (A : Op F X) (B : Op F Y) : opSum A B = opSumR A B := rfl

end OpSumR

section Hadamard

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def rq (F : Type) [Fintype F] : ℂ := ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)

lemma rq_sq : (rq F) ^ 2 = (Fintype.card F : ℂ) := by
  unfold rq
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

lemma rq_ne_zero : (rq F) ≠ 0 := by
  intro h
  have h2 := rq_sq (F := F)
  rw [h, zero_pow two_ne_zero] at h2
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h2.symm

lemma star_rq : star (rq F) = rq F := by
  unfold rq
  exact Complex.conj_ofReal _

lemma had_apply (z x : X → F) :
    (hadamardPow : Op F X) z x = traceChar F (x ⬝ᵥ z) / rq F ^ Fintype.card X := rfl

lemma had_unitary : (hadamardPow : Op F X)ᴴ * hadamardPow = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, had_apply, star_div₀, star_pow, star_rq,
    star_traceChar]
  have h : ∀ z : X → F, traceChar F (-(x ⬝ᵥ z)) / rq F ^ Fintype.card X *
      (traceChar F (x' ⬝ᵥ z) / rq F ^ Fintype.card X) =
      traceChar F ((x' - x) ⬝ᵥ z) / (Fintype.card F : ℂ) ^ Fintype.card X := by
    intro z
    rw [div_mul_div_comm, ← traceChar_add, ← pow_add, ← two_mul, pow_mul, rq_sq]
    congr 2
    simp only [sub_dotProduct]
    ring
  simp only [h]
  rw [← Finset.sum_div, sum_traceChar_dot]
  have hq : (Fintype.card F : ℂ) ^ Fintype.card X ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Fintype.card_ne_zero
  by_cases hxx : x = x'
  · subst hxx
    simp [hq]
  · rw [if_neg (fun h2 => hxx (sub_eq_zero.mp h2).symm), if_neg hxx, zero_div]

lemma had_unitary' : (hadamardPow : Op F X) * (hadamardPow : Op F X)ᴴ = 1 :=
  mul_eq_one_comm.mp had_unitary

lemma had_pauli (a b : X → F) :
    (hadamardPow : Op F X) * pauli a b * (hadamardPow : Op F X)ᴴ =
      traceChar F (-(a ⬝ᵥ b)) • pauli (-b) a := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]
  have h1 : ∀ w : X → F, ((hadamardPow : Op F X) * pauli a b) y w =
      traceChar F ((w + a) ⬝ᵥ y) / rq F ^ Fintype.card X * traceChar F (b ⬝ᵥ w) := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (w + a)]
    · rw [pauli_apply, if_pos rfl, had_apply]
    · intro z _ hz
      rw [pauli_apply, if_neg hz, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1, Matrix.conjTranspose_apply, had_apply, star_div₀, star_pow, star_rq,
    star_traceChar]
  have h2 : ∀ w : X → F, traceChar F ((w + a) ⬝ᵥ y) / rq F ^ Fintype.card X *
      traceChar F (b ⬝ᵥ w) * (traceChar F (-(w ⬝ᵥ x)) / rq F ^ Fintype.card X) =
      traceChar F (a ⬝ᵥ y) * (traceChar F ((y + b - x) ⬝ᵥ w) /
        (Fintype.card F : ℂ) ^ Fintype.card X) := by
    intro w
    rw [div_mul_eq_mul_div, div_mul_div_comm, mul_div_assoc', ← pow_add, ← two_mul, pow_mul,
      rq_sq]
    congr 1
    rw [← traceChar_add, ← traceChar_add, ← traceChar_add]
    congr 1
    simp only [add_dotProduct, sub_dotProduct, dotProduct_comm w y, dotProduct_comm w x,
      dotProduct_comm b w]
    ring
  simp only [h2]
  rw [← Finset.mul_sum, ← Finset.sum_div, sum_traceChar_dot]
  have hq : (Fintype.card F : ℂ) ^ Fintype.card X ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Fintype.card_ne_zero
  by_cases hyx : y = x + -b
  · have : y + b - x = 0 := by rw [hyx]; abel
    rw [if_pos this, if_pos hyx, div_self hq, mul_one, ← traceChar_add]
    congr 1
    rw [hyx]
    simp only [dotProduct_add, dotProduct_neg]
    ring
  · have : ¬ y + b - x = 0 := by
      intro h
      apply hyx
      rw [show y = y + b - x + (x + -b) by abel, h, zero_add]
    rw [if_neg this, if_neg hyx]
    simp

lemma had_sum {Y : Type} [Fintype Y] [DecidableEq Y] :
    (hadamardPow : Op F (X ⊕ Y)) = opSum (hadamardPow : Op F X) (hadamardPow : Op F Y) := by
  ext z x
  simp only [opSum, Matrix.of_apply, had_apply, Fintype.card_sum, pow_add]
  have : x ⬝ᵥ z = (x ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [this, traceChar_add]
  field_simp

end Hadamard

section Layer

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_update {M : Type} [AddCommMonoid M] (y : V → F) (v : V) (f : (V → F) → M)
    (hf : ∀ z : V → F, ¬ (∀ u, u ≠ v → z u = y u) → f z = 0) :
    ∑ z, f z = ∑ c : F, f (Function.update y v c) := by
  classical
  have hinj : ∀ a ∈ (Finset.univ : Finset F), ∀ a' ∈ (Finset.univ : Finset F),
      Function.update y v a = Function.update y v a' → a = a' := by
    intro a _ a' _ h
    have := congrFun h v
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (fun c : F => Function.update y v c))), Finset.sum_image hinj]
  intro z _ hz
  apply hf
  intro hcond
  apply hz
  rw [Finset.mem_image]
  refine ⟨z v, Finset.mem_univ _, ?_⟩
  funext u
  by_cases hu : u = v
  · subst hu
    rw [Function.update_self]
  · rw [Function.update_of_ne hu]
    exact (hcond u hu).symm

/-- A single-qudit operator placed on the qudit `v`. -/
noncomputable def Gv (v : V) (G : Op F Unit) : Op F V :=
  Matrix.of fun y x => G (fun _ => y v) (fun _ => x v) *
    (if ∀ u, u ≠ v → y u = x u then 1 else 0)

lemma placeSup_unit (v : V) (G : Op F Unit) :
    placeSup (unitEmb v) (sandwich G Gᴴ) = sandwich (Gv v G) (Gv v G)ᴴ := by
  classical
  apply LinearMap.ext
  intro ρ
  ext y y'
  rw [placeSup_apply, sandwich_apply', Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [liouville_sandwich]
  have hu : ∀ z : V → F, z ∘ unitEmb v = fun _ => z v := fun z => rfl
  simp only [hu, Gv, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul', range_unitEmb]
  by_cases h1 : ∀ u, u ≠ v → y u = x u
  · by_cases h2 : ∀ u, u ≠ v → y' u = x' u
    · rw [if_pos (fun u hu => ⟨h1 u hu, h2 u hu⟩), if_pos h1, if_pos h2]
      simp
      ring
    · rw [if_neg (fun h => h2 (fun u hu => (h u hu).2)), if_neg h2]
      simp
  · rw [if_neg (fun h => h1 (fun u hu => (h u hu).1)), if_neg h1]
    simp

/-- The product of placed single-qudit operators over a list of distinct qudits. -/
noncomputable def prodGv (G : Op F Unit) (l : List V) : Op F V :=
  (l.map fun v => Gv v G).prod

lemma prodGv_apply (G : Op F Unit) (l : List V) (hl : l.Nodup) (y x : V → F) :
    prodGv G l y x = (l.map fun v => G (fun _ => y v) (fun _ => x v)).prod *
      (if ∀ u, u ∉ l → y u = x u then 1 else 0) := by
  classical
  induction l generalizing y with
  | nil =>
    simp only [prodGv, List.map_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil,
      not_false_eq_true, forall_const, one_mul]
    by_cases h : y = x
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h2 => h (funext h2))]
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    show (Gv v G * prodGv G l) y x = _
    rw [Matrix.mul_apply, sum_update y v]
    · have key : ∀ c : F, Gv v G y (Function.update y v c) * prodGv G l (Function.update y v c) x =
          if c = x v then G (fun _ => y v) (fun _ => x v) *
            ((l.map fun w => G (fun _ => y w) (fun _ => x w)).prod *
              (if ∀ u, u ∉ v :: l → y u = x u then 1 else 0)) else 0 := by
        intro c
        rw [ih hl.2]
        have hl' : (l.map fun w => G (fun _ => Function.update y v c w) (fun _ => x w)) =
            (l.map fun w => G (fun _ => y w) (fun _ => x w)) := by
          apply List.map_congr_left
          intro w hw
          have : w ≠ v := fun h => hl.1 (h ▸ hw)
          rw [Function.update_of_ne this]
        rw [hl']
        simp only [Gv, Matrix.of_apply, Function.update_self]
        have hc1 : ∀ u, u ≠ v → y u = Function.update y v c u := fun u hu => by
          rw [Function.update_of_ne hu]
        rw [if_pos hc1, mul_one]
        by_cases hc : c = x v
        · subst hc
          rw [if_pos rfl]
          have : (∀ u, u ∉ l → Function.update y v (x v) u = x u) ↔
              (∀ u, u ∉ v :: l → y u = x u) := by
            constructor
            · intro h u hu
              rw [List.mem_cons, not_or] at hu
              have := h u hu.2
              rwa [Function.update_of_ne hu.1] at this
            · intro h u hu
              by_cases huv : u = v
              · subst huv
                rw [Function.update_self]
              · rw [Function.update_of_ne huv]
                exact h u (by rw [List.mem_cons, not_or]; exact ⟨huv, hu⟩)
          by_cases h3 : ∀ u, u ∉ v :: l → y u = x u
          · rw [if_pos (this.mpr h3), if_pos h3]
          · rw [if_neg (fun h => h3 (this.mp h)), if_neg h3]
        · rw [if_neg hc]
          have : ¬ (∀ u, u ∉ l → Function.update y v c u = x u) := by
            intro h
            apply hc
            have := h v hl.1
            rwa [Function.update_self] at this
          rw [if_neg this]
          ring
      simp only [key]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true, List.map_cons, List.prod_cons]
      ring
    · intro z hz
      simp only [Gv, Matrix.of_apply]
      rw [if_neg (fun h => hz (fun u hu => (h u hu).symm)), mul_zero, zero_mul]

lemma layerSup_had (ζ : Empty → ℂ) (l : List V) :
    layerSup (l.map fun v => (Gate.had false v : Gate F V Empty)) ζ =
      sandwich (prodGv hadamard l) (prodGv hadamard l)ᴴ := by
  induction l with
  | nil =>
    apply LinearMap.ext
    intro ρ
    simp [layerSup, sandwich_apply', prodGv]
  | cons v l ih =>
    simp only [List.map_cons]
    show (Gate.had false v : Gate F V Empty).sup ζ ∘ₗ
      layerSup (l.map fun v => (Gate.had false v : Gate F V Empty)) ζ = _
    rw [ih]
    show placeSup (unitEmb v) (sandwich hadamard (hadamard)ᴴ) ∘ₗ _ = _
    rw [placeSup_unit, sandwich_comp, ← Matrix.conjTranspose_mul]
    rfl

lemma prodGv_univ_had :
    prodGv (hadamard : Op F Unit) ((Finset.univ : Finset V).toList) = hadamardPow := by
  ext y x
  rw [prodGv_apply _ _ (Finset.nodup_toList _), if_pos (fun u hu => absurd
    (Finset.mem_toList.mpr (Finset.mem_univ u)) hu), mul_one, Finset.prod_map_toList, had_apply]
  have : ∀ v, (hadamard : Op F Unit) (fun _ => y v) (fun _ => x v) =
      traceChar F (x v * y v) / rq F := by
    intro v
    show (hadamardPow : Op F Unit) (fun _ => y v) (fun _ => x v) = _
    rw [had_apply]
    simp [dotProduct]
  simp only [this]
  rw [Finset.prod_div_distrib, ← traceChar_sum, Finset.prod_const, Finset.card_univ]
  rfl

end Layer

section Duality

lemma dual_anti {N : Type} [Fintype N] {A B : Submodule F (N → F)} (h : A ≤ B) :
    dual B ≤ dual A := fun x hx c hc => hx c (h hc)

lemma finrank_dual {N : Type} [Fintype N] [DecidableEq N] (W : Submodule F (N → F)) :
    Module.finrank F W + Module.finrank F (dual W) = Fintype.card N := by
  set b := Pi.basisFun F N with hb
  have key : ∀ x w : N → F, b.toDual x w = x ⬝ᵥ w := by
    intro x w
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    simp only [map_smul, Module.Basis.toDual_apply_left, smul_eq_mul, hb, Pi.basisFun_repr,
      dotProduct]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hdual : dual W = W.dualAnnihilator.comap
      (b.toDualEquiv : (N → F) →ₗ[F] Module.Dual F (N → F)) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    constructor
    · intro hx w hw
      rw [LinearEquiv.coe_coe, Module.Basis.toDualEquiv_apply, key]
      exact hx w hw
    · intro hx w hw
      have := hx w hw
      rw [LinearEquiv.coe_coe, Module.Basis.toDualEquiv_apply, key] at this
      exact this
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h2 : Module.finrank F (dual W) = Module.finrank F W.dualAnnihilator := by
    rw [hdual, Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  rw [h2, h1, Module.finrank_fintype_fun_eq_card]

lemma dual_dual {N : Type} [Fintype N] [DecidableEq N] (W : Submodule F (N → F)) :
    dual (dual W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw x hx
    rw [dotProduct_comm]
    exact hx w hw
  · have h1 := finrank_dual W
    have h2 := finrank_dual (dual W)
    omega

lemma dual_sup {N : Type} [Fintype N] (A B : Submodule F (N → F)) :
    dual (A ⊔ B) = dual A ⊓ dual B := by
  apply le_antisymm
  · exact le_inf (dual_anti le_sup_left) (dual_anti le_sup_right)
  · intro x hx c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
    rw [dotProduct_add, (Submodule.mem_inf.mp hx).1 a ha, (Submodule.mem_inf.mp hx).2 b hb,
      add_zero]

open Classical in
lemma sum_char_sub {N : Type} [Fintype N] [DecidableEq N] (S : Submodule F (N → F))
    (v : N → F) :
    ∑ s : S, traceChar F ((s : N → F) ⬝ᵥ v) = if v ∈ dual S then (Nat.card S : ℂ) else 0 := by
  classical
  by_cases hv : v ∈ dual S
  · rw [if_pos hv]
    have : ∀ s : S, traceChar F ((s : N → F) ⬝ᵥ v) = 1 := by
      intro s
      rw [dotProduct_comm, hv s s.2, traceChar_zero]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Nat.card_eq_fintype_card]
  · rw [if_neg hv]
    have : ∃ s0 ∈ S, v ⬝ᵥ s0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv h
    obtain ⟨s0, hs0, hne⟩ := this
    obtain ⟨t, ht⟩ := traceChar_nontrivial (v ⬝ᵥ s0) hne
    have hshift : ∑ s : S, traceChar F ((s : N → F) ⬝ᵥ v) =
        traceChar F ((v ⬝ᵥ s0) * t) * ∑ s : S, traceChar F ((s : N → F) ⬝ᵥ v) := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight (⟨t • s0, S.smul_mem t hs0⟩ : S))]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [Equiv.coe_addRight, Submodule.coe_add, add_dotProduct, smul_dotProduct,
        smul_eq_mul, traceChar_add]
      rw [dotProduct_comm s0 v]
      ring
    have h2 : (1 - traceChar F ((v ⬝ᵥ s0) * t)) * ∑ s : S, traceChar F ((s : N → F) ⬝ᵥ v) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h).symm ht
    · exact h

end Duality

section Fourier

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K']

lemma finrank_map_mkQ {N : Type} [Fintype N] [DecidableEq N] (S P : Submodule F (N → F))
    (h : S ≤ P) : Module.finrank F (P.map S.mkQ) + Module.finrank F S = Module.finrank F P := by
  let f : P →ₗ[F] (N → F) ⧸ S := S.mkQ ∘ₗ P.subtype
  have hr : LinearMap.range f = P.map S.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : Module.finrank F (LinearMap.ker f) = Module.finrank F S := by
    have : LinearMap.ker f = S.comap P.subtype := by
      ext x
      simp [f, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, hk] at this
  exact this

lemma sqrt_card_pow (a : ℕ) :
    (((Real.sqrt (((Fintype.card F : ℕ) : ℝ) ^ a) : ℝ)) : ℂ) = rq F ^ a := by
  unfold rq
  rw [← Complex.ofReal_pow]
  congr 1
  rw [show ((Fintype.card F : ℕ) : ℝ) ^ a = ((Real.sqrt (Fintype.card F)) ^ a) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

lemma natCard_sub {N : Type} [Fintype N] (S : Submodule F (N → F)) :
    Nat.card S = Fintype.card F ^ Module.finrank F S := by
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := S)]

/-- The Fourier transform of a coset state is a coset state of the dual code. -/
lemma fourier_iso (D Dp : EncodedCode F V K K') (h : IsDualEncoding D Dp) :
    (hadamardPow : Op F V) * D.isometry = Dp.isometry * (hadamardPow : Op F (K ⊕ K')) := by
  classical
  obtain ⟨hD, hCSS, hDp, hdot⟩ := h
  have hX : Dp.CX = D.CZ := congrArg CSSCode.CX hCSS
  have hZ : Dp.CZ = D.CX := congrArg CSSCode.CZ hCSS
  have hS' : Dp.stab = D.CX ⊓ dual D.CZ := by
    show Dp.CZ ⊓ dual Dp.CX = _
    rw [hX, hZ]
  have hSdef : D.stab = D.CZ ⊓ dual D.CX := rfl
  -- membership facts
  have F1 : ∀ x, D.enc x ∈ D.CZ ⊔ dual D.CX := by
    intro x
    have : D.encQ x ∈ (D.CZ ⊔ dual D.CX).map D.stab.mkQ := by
      rw [← hD.2.1]
      exact ⟨x, rfl⟩
    obtain ⟨w, hw, hweq⟩ := this
    have hdiff : D.enc x - w ∈ D.stab := (Submodule.Quotient.eq _).mp hweq.symm
    have := Submodule.add_mem _ hw
      ((show D.stab ≤ D.CZ ⊔ dual D.CX from le_trans inf_le_left le_sup_left) hdiff)
    simpa using this
  have F2 : ∀ t, Dp.enc t ∈ D.CX ⊔ dual D.CZ := by
    intro t
    have : Dp.encQ t ∈ (Dp.CZ ⊔ dual Dp.CX).map Dp.stab.mkQ := by
      rw [← hDp.2.1]
      exact ⟨t, rfl⟩
    obtain ⟨w, hw, hweq⟩ := this
    have hdiff : Dp.enc t - w ∈ Dp.stab := (Submodule.Quotient.eq _).mp hweq.symm
    have hle : Dp.stab ≤ Dp.CZ ⊔ dual Dp.CX :=
      (show Dp.CZ ⊓ dual Dp.CX ≤ Dp.CZ ⊔ dual Dp.CX from le_trans inf_le_left le_sup_left)
    have := Submodule.add_mem _ hw (hle hdiff)
    rw [hX, hZ] at this
    simpa using this
  have F3 : ∀ u ∈ D.CZ ⊔ dual D.CX, ∀ w ∈ Dp.stab, u ⬝ᵥ w = 0 := by
    intro u hu w hw
    rw [hS'] at hw
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_dotProduct, dotProduct_comm z w, (Submodule.mem_inf.mp hw).2 z hz,
      hd w (Submodule.mem_inf.mp hw).1, add_zero]
  have F4 : ∀ u ∈ D.CX ⊔ dual D.CZ, ∀ s ∈ D.stab, u ⬝ᵥ s = 0 := by
    intro u hu s hs
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_dotProduct, dotProduct_comm z s, (Submodule.mem_inf.mp hs).2 z hz,
      hd s (Submodule.mem_inf.mp hs).1, add_zero]
  have F5 : Dp.stab ≤ D.CX ⊔ dual D.CZ := by
    rw [hS']
    exact (show D.CX ⊓ dual D.CZ ≤ D.CX ⊔ dual D.CZ from le_trans inf_le_left le_sup_left)
  have F6 : dual D.stab = D.CX ⊔ dual D.CZ := by
    rw [hSdef]
    conv_rhs => rw [← dual_dual (D.CX ⊔ dual D.CZ)]
    rw [dual_sup, dual_dual, inf_comm]
  -- normalisation
  set a := Module.finrank F D.stab with ha
  set b := Module.finrank F Dp.stab with hb
  have hdim : a + b + (Fintype.card K + Fintype.card K') = Fintype.card V := by
    have e1 := finrank_map_mkQ D.stab (D.CZ ⊔ dual D.CX)
      (show D.CZ ⊓ dual D.CX ≤ D.CZ ⊔ dual D.CX from le_trans inf_le_left le_sup_left)
    have e2 : Module.finrank F ((D.CZ ⊔ dual D.CX).map D.stab.mkQ) =
        Fintype.card K + Fintype.card K' := by
      rw [← hD.2.1, LinearMap.finrank_range_of_inj hD.1, Module.finrank_fintype_fun_eq_card,
        Fintype.card_sum]
    have e3 : Dp.stab = dual (dual D.CX ⊔ D.CZ) := by
      rw [hS', dual_sup, dual_dual]
    have e4 := finrank_dual (dual D.CX ⊔ D.CZ)
    rw [← e3] at e4
    have e4' : Module.finrank F ↥(D.CZ ⊔ dual D.CX) + Module.finrank F Dp.stab =
        Fintype.card V := by
      rw [sup_comm]
      exact e4
    have e5 : Module.finrank F ↥(D.CZ ⊔ dual D.CX) ≤ Fintype.card V := by
      have := Submodule.finrank_le (D.CZ ⊔ dual D.CX)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    omega
  have hnorm : ((Real.sqrt (Nat.card D.stab) : ℂ))⁻¹ * (Nat.card D.stab : ℂ) /
      rq F ^ Fintype.card V =
      ((Real.sqrt (Nat.card Dp.stab) : ℂ))⁻¹ / rq F ^ Fintype.card (K ⊕ K') := by
    rw [natCard_sub, natCard_sub, Nat.cast_pow, Nat.cast_pow]
    have e1 := sqrt_card_pow (F := F) a
    have e2 := sqrt_card_pow (F := F) b
    rw [← ha, ← hb]
    push_cast at e1 e2 ⊢
    rw [e1, e2, ← rq_sq, Fintype.card_sum, ← hdim]
    have hr := rq_ne_zero (F := F)
    field_simp
    ring
  ext v x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- left-hand side as a sum over the stabilizer
  have hL : ∑ z, (hadamardPow : Op F V) v z * D.isometry z x =
      ((Real.sqrt (Nat.card D.stab) : ℂ))⁻¹ / rq F ^ Fintype.card V *
        (traceChar F (D.enc x ⬝ᵥ v) * ∑ s : D.stab, traceChar F ((s : V → F) ⬝ᵥ v)) := by
    have h1 : ∀ z, (hadamardPow : Op F V) v z * D.isometry z x =
        if z - D.enc x ∈ D.stab then ((Real.sqrt (Nat.card D.stab) : ℂ))⁻¹ /
          rq F ^ Fintype.card V * traceChar F (z ⬝ᵥ v) else 0 := by
      intro z
      simp only [had_apply, EncodedCode.isometry, Matrix.of_apply]
      split_ifs <;> ring
    simp only [h1]
    rw [← Equiv.sum_comp (Equiv.addRight (D.enc x))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (· ∈ D.stab))
      (p := fun z => z ∈ D.stab) (by simp)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [add_dotProduct, traceChar_add]
    ring
  rw [hL, sum_char_sub]
  by_cases hv : v ∈ dual D.stab
  · rw [if_pos hv]
    have hv' : v ∈ D.CX ⊔ dual D.CZ := F6 ▸ hv
    have hex : ∃ t0, v - Dp.enc t0 ∈ Dp.stab := by
      have : Dp.stab.mkQ v ∈ LinearMap.range Dp.encQ := by
        rw [hDp.2.1, hX, hZ]
        exact ⟨v, hv', rfl⟩
      obtain ⟨t0, ht0⟩ := this
      exact ⟨t0, (Submodule.Quotient.eq _).mp ht0.symm⟩
    obtain ⟨t0, ht0⟩ := hex
    have huniq : ∀ t, v - Dp.enc t ∈ Dp.stab → t = t0 := by
      intro t ht
      apply hDp.1
      show Dp.stab.mkQ (Dp.enc t) = Dp.stab.mkQ (Dp.enc t0)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have := Submodule.sub_mem _ ht0 ht
      rw [show v - Dp.enc t0 - (v - Dp.enc t) = Dp.enc t - Dp.enc t0 by abel] at this
      exact this
    rw [Finset.sum_eq_single t0]
    · simp only [EncodedCode.isometry, Matrix.of_apply, if_pos ht0, had_apply]
      have hphase : D.enc x ⬝ᵥ v = x ⬝ᵥ t0 := by
        rw [show v = Dp.enc t0 + (v - Dp.enc t0) by abel, dotProduct_add, hdot,
          F3 _ (F1 x) _ ht0, add_zero]
      rw [hphase]
      calc ((Real.sqrt (Nat.card D.stab) : ℂ))⁻¹ / rq F ^ Fintype.card V *
            (traceChar F (x ⬝ᵥ t0) * (Nat.card D.stab : ℂ))
          = (((Real.sqrt (Nat.card D.stab) : ℂ))⁻¹ * (Nat.card D.stab : ℂ) /
              rq F ^ Fintype.card V) * traceChar F (x ⬝ᵥ t0) := by ring
        _ = (((Real.sqrt (Nat.card Dp.stab) : ℂ))⁻¹ / rq F ^ Fintype.card (K ⊕ K')) *
              traceChar F (x ⬝ᵥ t0) := by rw [hnorm]
        _ = _ := by ring
    · intro t _ ht
      simp only [EncodedCode.isometry, Matrix.of_apply]
      rw [if_neg (fun h => ht (huniq t h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv, mul_zero, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    simp only [EncodedCode.isometry, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro ht
    apply hv
    rw [F6]
    have := Submodule.add_mem _ (F2 t) (F5 ht)
    simpa using this

end Fourier

section EncodeH

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] {L : Type} [Fintype L] [DecidableEq L]

/-- Reordering of registers `(K ⊕ K') ⊕ L ≃ (K ⊕ L) ⊕ K'` on basis labels. -/
def πeq : (((K ⊕ K') ⊕ L) → F) ≃ (((K ⊕ L) ⊕ K') → F) where
  toFun x := Sum.elim (regOf x) (gaugeOf x)
  invFun y := Sum.elim (Sum.elim (fun k => y (Sum.inl (Sum.inl k))) (fun k' => y (Sum.inr k')))
    (fun l => y (Sum.inl (Sum.inr l)))
  left_inv x := by
    funext z
    rcases z with (k | k') | l <;> rfl
  right_inv y := by
    funext z
    rcases z with (k | l) | k' <;> rfl

def relab (M : Op F ((K ⊕ L) ⊕ K')) : Op F ((K ⊕ K') ⊕ L) :=
  Matrix.of fun x x' => M (πeq x) (πeq x')

lemma relab_mul (M N : Op F ((K ⊕ L) ⊕ K')) : relab (M * N) = relab M * relab N := by
  ext x x'
  simp only [relab, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp πeq (fun w => M (πeq x) w * N w (πeq x'))).symm

lemma relab_conjTranspose (M : Op F ((K ⊕ L) ⊕ K')) : relab Mᴴ = (relab M)ᴴ := by
  ext x x'
  rfl

lemma Gm_relab (ρ : Op F (K ⊕ L)) (γ : Op F K') : Gm ρ γ = relab (opSum ρ γ) := by
  ext x x'
  rfl

lemma Hbig_relab :
    opSumR (hadamardPow : Op F (K ⊕ K')) (1 : Op F L) =
      relab (opSum (opSum (hadamardPow : Op F K) (1 : Op F L)) (hadamardPow : Op F K')) := by
  ext x x'
  simp only [opSumR, relab, opSum, Matrix.of_apply, had_sum]
  show (hadamardPow : Op F K) ((x ∘ Sum.inl) ∘ Sum.inl) ((x' ∘ Sum.inl) ∘ Sum.inl) *
      (hadamardPow : Op F K') ((x ∘ Sum.inl) ∘ Sum.inr) ((x' ∘ Sum.inl) ∘ Sum.inr) *
      (1 : Op F L) (x ∘ Sum.inr) (x' ∘ Sum.inr) =
    (hadamardPow : Op F K) ((x ∘ Sum.inl) ∘ Sum.inl) ((x' ∘ Sum.inl) ∘ Sum.inl) *
      (1 : Op F L) (x ∘ Sum.inr) (x' ∘ Sum.inr) *
      (hadamardPow : Op F K') ((x ∘ Sum.inl) ∘ Sum.inr) ((x' ∘ Sum.inl) ∘ Sum.inr)
  ring

lemma Wm_opSumR (Dd : DecoratedCode F V K K') :
    Wm Dd L = opSumR Dd.isometry (1 : Op F L) := by
  ext y x
  simp [Wm, opSumR, Matrix.one_apply]

lemma opSumR_smul_left {X Y X' Y' : Type} (c : ℂ) (A : Matrix (X → F) (Y → F) ℂ)
    (B : Matrix (X' → F) (Y' → F) ℂ) : opSumR (c • A) B = c • opSumR A B := by
  ext x y
  simp [opSumR, mul_assoc]

lemma encode_H (D Dp : EncodedCode F V K K') (h : IsDualEncoding D Dp) (Γ Γ' : Set (Op F K'))
    (E E' : Set (Finset V)) (ρ : Op F (K ⊕ L)) (γ : Op F K') :
    sandwich (opSum (hadamardPow : Op F V) (1 : Op F L))
        (opSum (hadamardPow : Op F V) (1 : Op F L))ᴴ
        ((⟨D, Γ, E⟩ : DecoratedCode F V K K').encodeExt L ρ γ) =
      (⟨Dp, Γ', E'⟩ : DecoratedCode F V K K').encodeExt L
        (sandwich (opSum (hadamardPow : Op F K) (1 : Op F L))
          (opSum (hadamardPow : Op F K) (1 : Op F L))ᴴ ρ)
        ((hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) := by
  have hW : opSum (hadamardPow : Op F V) (1 : Op F L) *
      Wm (⟨D, Γ, E⟩ : DecoratedCode F V K K') L =
      Wm (⟨Dp, Γ', E'⟩ : DecoratedCode F V K K') L *
        opSumR (hadamardPow : Op F (K ⊕ K')) (1 : Op F L) := by
    rw [Wm_opSumR, Wm_opSumR, opSum_eq_opSumR, opSumR_mul, opSumR_mul]
    congr 1
    exact fourier_iso D Dp h
  set U := opSum (hadamardPow : Op F V) (1 : Op F L) with hU
  set Hb := opSumR (hadamardPow : Op F (K ⊕ K')) (1 : Op F L) with hHb
  set A := opSum (opSum (hadamardPow : Op F K) (1 : Op F L)) (hadamardPow : Op F K') with hA
  have hG : Hb * Gm ρ γ * Hbᴴ = Gm (sandwich (opSum (hadamardPow : Op F K) (1 : Op F L))
      (opSum (hadamardPow : Op F K) (1 : Op F L))ᴴ ρ)
      ((hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) := by
    rw [hHb, Hbig_relab, Gm_relab, ← relab_conjTranspose, ← relab_mul, ← relab_mul, Gm_relab]
    congr 1
    simp only [opSum_eq_opSumR]
    rw [opSumR_mul, opSumR_conjTranspose, opSumR_mul, sandwich_apply']
    congr 1
    simp only [Matrix.mul_assoc]
  rw [sandwich_apply', encodeExt_eq, encodeExt_eq, ← hG]
  calc U * (Wm (⟨D, Γ, E⟩ : DecoratedCode F V K K') L * Gm ρ γ *
        (Wm (⟨D, Γ, E⟩ : DecoratedCode F V K K') L)ᴴ * Uᴴ)
      = (U * Wm (⟨D, Γ, E⟩ : DecoratedCode F V K K') L) * Gm ρ γ *
          (U * Wm (⟨D, Γ, E⟩ : DecoratedCode F V K K') L)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hW, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

lemma Hext_unitary :
    (opSum (hadamardPow : Op F V) (1 : Op F L))ᴴ * opSum (hadamardPow : Op F V) (1 : Op F L) = 1 := by
  rw [opSum_eq_opSumR, opSumR_conjTranspose, opSumR_mul, had_unitary, Matrix.conjTranspose_one,
    Matrix.one_mul, opSumR_one]

lemma Hext_pauli (c d : (V ⊕ L) → F) :
    opSum (hadamardPow : Op F V) (1 : Op F L) * pauli c d *
        (opSum (hadamardPow : Op F V) (1 : Op F L))ᴴ =
      traceChar F (-((c ∘ Sum.inl) ⬝ᵥ (d ∘ Sum.inl))) •
        pauli (Sum.elim (-(d ∘ Sum.inl)) (c ∘ Sum.inr)) (Sum.elim (c ∘ Sum.inl) (d ∘ Sum.inr)) := by
  have hc : pauli c d = opSum (pauli (c ∘ Sum.inl) (d ∘ Sum.inl)) (pauli (c ∘ Sum.inr) (d ∘ Sum.inr)) := by
    rw [opSum_pauli, Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]
  rw [hc, opSum_eq_opSumR, opSum_eq_opSumR, opSumR_mul, opSumR_conjTranspose, opSumR_mul,
    had_pauli, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, opSumR_smul_left,
    ← opSum_eq_opSumR, opSum_pauli]

end EncodeH

section CoreH

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] {L : Type} [Fintype L] [DecidableEq L]

/-- The vectors of the conjugated Pauli `H X^c Z^d H†` (up to phase). -/
def hX (c d : (V ⊕ L) → F) : (V ⊕ L) → F := Sum.elim (-(d ∘ Sum.inl)) (c ∘ Sum.inr)
def hZ (c d : (V ⊕ L) → F) : (V ⊕ L) → F := Sum.elim (c ∘ Sum.inl) (d ∘ Sum.inr)

lemma bracket_H (E1 E2 E3 E4 a0 b0 a0' b0' : (V ⊕ L) → F) (τ : Op F (V ⊕ L)) : ∃ c : ℂ,
    pauli E1 E2 * ((opSum (hadamardPow : Op F V) (1 : Op F L) *
      ((pauli a0 b0 * (τ * pauli a0' b0')) * (opSum (hadamardPow : Op F V) (1 : Op F L))ᴴ)) *
      pauli E3 E4) =
    c • (pauli (E1 + hX a0 b0) (E2 + hZ a0 b0) *
      ((opSum (hadamardPow : Op F V) (1 : Op F L) *
        (τ * (opSum (hadamardPow : Op F V) (1 : Op F L))ᴴ)) *
      pauli (hX a0' b0' + E3) (hZ a0' b0' + E4))) := by
  set U := opSum (hadamardPow : Op F V) (1 : Op F L) with hU
  have hUU : Uᴴ * U = 1 := Hext_unitary
  have hA : U * pauli a0 b0 * Uᴴ = traceChar F (-((a0 ∘ Sum.inl) ⬝ᵥ (b0 ∘ Sum.inl))) •
      pauli (hX a0 b0) (hZ a0 b0) := Hext_pauli (L := L) a0 b0
  have hB : U * pauli a0' b0' * Uᴴ = traceChar F (-((a0' ∘ Sum.inl) ⬝ᵥ (b0' ∘ Sum.inl))) •
      pauli (hX a0' b0') (hZ a0' b0') := Hext_pauli (L := L) a0' b0'
  have hsplit : U * ((pauli a0 b0 * (τ * pauli a0' b0')) * Uᴴ) =
      (U * pauli a0 b0 * Uᴴ) * (U * (τ * Uᴴ)) * (U * pauli a0' b0' * Uᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
  rw [hsplit, hA, hB]
  have hE := pauli_mul E1 E2 (hX a0 b0) (hZ a0 b0)
  have hE' := pauli_mul (hX a0' b0') (hZ a0' b0') E3 E4
  refine ⟨traceChar F (-((a0 ∘ Sum.inl) ⬝ᵥ (b0 ∘ Sum.inl))) *
    traceChar F (-((a0' ∘ Sum.inl) ⬝ᵥ (b0' ∘ Sum.inl))) *
    traceChar F (E2 ⬝ᵥ hX a0 b0) * traceChar F (hZ a0' b0' ⬝ᵥ E3), ?_⟩
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pauli E1 E2) (pauli (hX a0 b0) (hZ a0 b0)), hE, hE']
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  first
    | rfl
    | (congr 1; ring)

lemma mem_union_H (e1 e2 e3 e4 : V → F) (a0 b0 a0' b0' : (V ⊕ L) → F) (v : V)
    (hv : (Sum.inl v : V ⊕ L) ∈ σSup ((Sum.elim e1 (0 : L → F) + hX a0 b0,
      Sum.elim e2 0 + hZ a0 b0), (hX a0' b0' + Sum.elim e3 0, hZ a0' b0' + Sum.elim e4 0))) :
    v ∈ σSup ((e1, e2), (e3, e4)) ∨ (Sum.inl v : V ⊕ L) ∈ σSup ((a0, b0), (a0', b0')) := by
  rw [mem_σSup] at hv
  rw [mem_σSup, mem_σSup]
  simp only [Pi.add_apply, Sum.elim_inl, hX, hZ, Function.comp_apply, Pi.neg_apply] at hv
  by_contra hn
  push Not at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨k1, k2⟩, k3, k4⟩ := hn
  rw [h1, h2, h3, h4, k1, k2, k3, k4] at hv
  simp at hv

lemma tensorId_had {X : Type} [Fintype X] [DecidableEq X] :
    tensorId (sandwich (hadamardPow : Op F X) (hadamardPow : Op F X)ᴴ) L =
      sandwich (opSum (hadamardPow : Op F X) (1 : Op F L))
        (opSum (hadamardPow : Op F X) (1 : Op F L))ᴴ := by
  rw [tensorId_sandwich, opSum_conjTranspose]

lemma ft_core_H (D Dp : EncodedCode F V K K') (hDp : IsDualEncoding D Dp) (Γin : Set (Op F K'))
    (lamIn lamRun : ℝ) (Q : Circuit F V V V Empty 1)
    (hin : Q.inE = Function.Embedding.refl V) (hout : Q.outE = Function.Embedding.refl V)
    (hstep : ∀ ζ, Q.step 0 ζ = sandwich (hadamardPow : Op F V) (hadamardPow : Op F V)ᴴ)
    (ℓ : ℕ) (ρ : Op F (K ⊕ Fin ℓ)) (σ : Op F (V ⊕ Fin ℓ))
    (hσ : IsDev (extBad (atLeast (allSubsets V) lamIn) (Fin ℓ))
      ((⟨D, Γin, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encSet (Fin ℓ) {ρ}) σ)
    (Fa : Fin 1 → SupOp F V V)
    (hFa : IsAvoidingFault (badPow (atLeast (allSubsets V) lamRun) 1) Fa)
    (ζ : Empty → ℂ) :
    IsDev (extBad (atLeast (allSubsets V) (lamIn + lamRun)) (Fin ℓ))
      ((⟨Dp, (fun γ => (hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) '' Γin,
        atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K').encSet (Fin ℓ)
        (logicalImage {sandwich (hadamardPow : Op F K) (hadamardPow : Op F K)ᴴ} (Fin ℓ) ρ))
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
  rw [corruptedRun_one Q hin hout, hstep, tensorId_had, hFa0, tensorId_sum]
  set U := opSum (hadamardPow : Op F V) (1 : Op F (Fin ℓ)) with hU
  let R : Op F (V ⊕ Fin ℓ) →ₗ[ℂ] Op F (V ⊕ Fin ℓ) :=
    (∑ i, αc 0 i • tensorId (P' 0 i) (Fin ℓ)) ∘ₗ sandwich U Uᴴ
  show R σ ∈ _
  have key : ∀ τ', IsPauliDev (extBad (atLeast (allSubsets V) lamIn) (Fin ℓ))
      ((⟨D, Γin, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encSet (Fin ℓ) {ρ}) τ' →
      R τ' ∈ Submodule.span ℂ {τ | IsPauliDev (extBad (atLeast (allSubsets V) (lamIn + lamRun))
        (Fin ℓ)) ((⟨Dp, (fun γ => (hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) '' Γin,
          atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K').encSet (Fin ℓ)
          (logicalImage {sandwich (hadamardPow : Op F K) (hadamardPow : Op F K)ᴴ} (Fin ℓ) ρ)) τ} := by
    rintro τ' ⟨τ, ⟨ρ0, hρ0, γ, hγ, rfl⟩, P, ⟨a0, b0, a0', b0', rfl⟩, hPav, c, rfl⟩
    rw [Set.mem_singleton_iff] at hρ0
    subst ρ0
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
    obtain ⟨c', hc'⟩ := bracket_H (Sum.elim e1 (0 : Fin ℓ → F)) (Sum.elim e2 0) (Sum.elim e3 0)
      (Sum.elim e4 0) a0 b0 a0' b0'
      ((⟨D, Γin, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K').encodeExt (Fin ℓ) ρ γ)
    apply Submodule.subset_span
    refine ⟨_, ⟨tensorId (sandwich (hadamardPow : Op F K) (hadamardPow : Op F K)ᴴ) (Fin ℓ) ρ,
      ⟨_, rfl, rfl⟩, (hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ,
        Set.mem_image_of_mem _ hγ, rfl⟩,
      pauliSup (Sum.elim e1 0 + hX a0 b0) (Sum.elim e2 0 + hZ a0 b0) (hX a0' b0' + Sum.elim e3 0)
        (hZ a0' b0' + Sum.elim e4 0), ⟨_, _, _, _, rfl⟩, ?_, c', ?_⟩
    · rw [supSupp_pauliSup']
      rintro e he hsub
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, _⟩
      · have hcard : lamIn + lamRun ≤ (e0.card : ℝ) := he0.2
        have hsub' : e0 ⊆ supSupp (pauliSup e1 e2 e3 e4) ∪ (Finset.univ.filter fun v : V =>
            (Sum.inl v : V ⊕ Fin ℓ) ∈ supSupp (pauliSup a0 b0 a0' b0')) := by
          intro v hv
          have hv' := hsub (Finset.mem_map_of_mem Function.Embedding.inl hv)
          rw [Function.Embedding.inl_apply] at hv'
          rw [Finset.mem_union, Finset.mem_filter, supSupp_pauliSup', supSupp_pauliSup']
          rcases mem_union_H e1 e2 e3 e4 a0 b0 a0' b0' v hv' with h | h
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
    · have hτ := encode_H D Dp hDp Γin
        ((fun γ => (hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) '' Γin)
        (atLeast (allSubsets V) lamIn) (atLeast (allSubsets V) (lamIn + lamRun)) (L := Fin ℓ) ρ γ
      rw [tensorId_had, ← hτ]
      exact hc'
  exact Submodule.span_induction (p := fun x _ => R x ∈ _) (fun x hx => key x hx)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hσ

end CoreH

end C511

open C513 C511 in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K']
    (D Dp : EncodedCode F V K K') (hDp : IsDualEncoding D Dp)
    (lamIn lamRun : ℝ) (hIn : 0 ≤ lamIn) (hRun : 0 ≤ lamRun) (Γin : Set (Op F K')) :
    ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
      (Q : Circuit F N' V V M T),
      Q.UsesGateSet IsHadamardGate ∧ Fintype.card N' = Fintype.card V ∧ T = 1 ∧
      IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
        (⟨D, Γin, atLeast (allSubsets V) lamIn⟩ : DecoratedCode F V K K')
        (⟨Dp, (fun γ => (hadamardPow : Op F K') * γ * (hadamardPow : Op F K')ᴴ) '' Γin,
          atLeast (allSubsets V) (lamIn + lamRun)⟩ : DecoratedCode F V K K')
        {sandwich (hadamardPow : Op F K) (hadamardPow : Op F K)ᴴ} := by
  classical
  let gs : List (Gate F V Empty) :=
    (Finset.univ : Finset V).toList.map fun v => Gate.had false v
  let Q : Circuit F V V V Empty 1 :=
    ⟨Function.Embedding.refl V, Function.Embedding.refl V, fun _ ζ => layerSup gs ζ⟩
  have hstep : ∀ ζ, Q.step 0 ζ = sandwich (hadamardPow : Op F V) (hadamardPow : Op F V)ᴴ := by
    intro ζ
    show layerSup gs ζ = _
    rw [layerSup_had, prodGv_univ_had]
  refine ⟨V, inferInstance, inferInstance, Empty, 1, Q, ?_, rfl, rfl, wellFormed_refl gs,
    hDp.1, hDp.2.2.1, ?_⟩
  · refine ⟨fun _ => gs, ?_, fun _ => pairwise_gates _ (fun v => rfl), fun _ _ => rfl,
      fun x => x.elim⟩
    intro t g hg
    simp only [gs, List.mem_map] at hg
    obtain ⟨v, _, rfl⟩ := hg
    trivial
  · intro ℓ ρ σ hσ Fa hFa ζ
    exact ft_core_H D Dp hDp Γin lamIn lamRun Q rfl rfl hstep ℓ ρ σ hσ Fa hFa ζ
