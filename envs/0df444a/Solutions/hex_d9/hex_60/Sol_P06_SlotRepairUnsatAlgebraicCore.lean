-- Prove2me | solution 1 for P06_SlotRepairUnsatAlgebraicCore
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:50:28.639757+00:00
-- url     : https://prove2.me/submissions/bbe6fd22-d5c8-4aa9-a729-a76ffefa89bb

import Definitions.hex_e1.hex_60.Def_slotRepairSATCore

open Polynomial Classical

namespace SlotRepairHardness

/-- The one-variable Boolean relation criterion over arbitrary coefficients. -/
theorem univariate_boolean_ideal_criterion_general {R : Type*} [CommRing R]
    (p : Polynomial R) :
    p ∈ univariateBooleanIdeal ↔
      Polynomial.eval 0 p = 0 ∧ Polynomial.eval 1 p = 0 := by
  change p ∈ Ideal.span ({Polynomial.X ^ 2 - Polynomial.X} : Set (Polynomial R)) ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩
    constructor <;> simp
  · rintro ⟨h0, h1⟩
    have hx : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact h0
    rcases hx with ⟨q, hq⟩
    have hq1 : Polynomial.eval 1 q = 0 := by
      rw [hq, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at h1
      exact h1
    have hqdiv : Polynomial.X - Polynomial.C (1 : R) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr hq1
    rcases hqdiv with ⟨r, hr⟩
    have hfactor : Polynomial.X ^ 2 - Polynomial.X =
        Polynomial.X * (Polynomial.X - Polynomial.C (1 : R)) := by
      rw [mul_sub, pow_two]
      simp
    refine ⟨r, ?_⟩
    calc
      p = Polynomial.X * q := hq
      _ = Polynomial.X * ((Polynomial.X - Polynomial.C (1 : R)) * r) := by rw [hr]
      _ = (Polynomial.X * (Polynomial.X - Polynomial.C (1 : R))) * r := by rw [mul_assoc]
      _ = (Polynomial.X ^ 2 - Polynomial.X) * r := by rw [hfactor]

/-- Quotienting coefficients by an ideal reduces the lift criterion to the
one-variable Boolean relation criterion over the quotient. -/
theorem polynomial_boolean_ideal_lift_criterion {R : Type*} [CommRing R]
    (I : Ideal R) (p : Polynomial R) :
    p ∈ polynomialBooleanLiftIdeal I ↔
      Polynomial.eval 0 p ∈ I ∧ Polynomial.eval 1 p ∈ I := by
  let q := Ideal.Quotient.mk I
  let φ := Polynomial.mapRingHom q
  let L := polynomialBooleanLiftIdeal I
  have hsurj : Function.Surjective φ :=
    Polynomial.map_surjective q Ideal.Quotient.mk_surjective
  have hqker : RingHom.ker q = I := by
    ext a
    simp [q]
  have hker : RingHom.ker φ = Ideal.map Polynomial.C I := by
    change RingHom.ker (Polynomial.mapRingHom q) = _
    rw [Polynomial.ker_mapRingHom, hqker]
  have hcomp : φ.comp Polynomial.C = Polynomial.C.comp q := by
    ext a
    simp [φ, q]
  have hJ : Ideal.map q I = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, hqker]
  have hmap : Ideal.map φ L =
      Ideal.span {Polynomial.X ^ 2 - Polynomial.X} := by
    change Ideal.map φ (Ideal.map Polynomial.C I ⊔
      Ideal.span {Polynomial.X ^ 2 - Polynomial.X}) = _
    rw [Ideal.map_sup, Ideal.map_map, hcomp, ← Ideal.map_map, hJ]
    simp [Ideal.map_span, φ]
  have hcomap : Ideal.comap φ (Ideal.map φ L) = L := by
    rw [Ideal.comap_map_of_surjective (f := φ) hsurj L,
      ← RingHom.ker_eq_comap_bot φ, hker]
    dsimp [L, polynomialBooleanLiftIdeal]
    simp
  have hmem : p ∈ L ↔ φ p ∈ Ideal.map φ L := by
    constructor
    · intro hp
      have hc : p ∈ Ideal.comap φ (Ideal.map φ L) := by
        rw [hcomap]
        exact hp
      exact Ideal.mem_comap.mp hc
    · intro hp
      have hc : p ∈ Ideal.comap φ (Ideal.map φ L) := Ideal.mem_comap.mpr hp
      rw [hcomap] at hc
      exact hc
  have hquot : φ p ∈ Ideal.map φ L ↔
      Polynomial.eval 0 p ∈ I ∧ Polynomial.eval 1 p ∈ I := by
    rw [hmap]
    change Polynomial.map q p ∈
      Ideal.span {Polynomial.X ^ 2 - Polynomial.X} ↔ _
    have hbase := univariate_boolean_ideal_criterion_general (Polynomial.map q p)
    have hEval :
        (Polynomial.eval 0 (Polynomial.map q p) = 0 ∧
          Polynomial.eval 1 (Polynomial.map q p) = 0) ↔
          Polynomial.eval 0 p ∈ I ∧ Polynomial.eval 1 p ∈ I := by
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0),
          Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h1)⟩
      · rintro ⟨h0, h1⟩
        exact ⟨by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h0,
          by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h1⟩
    exact hbase.trans hEval
  exact hmem.trans hquot

/-- Reindexing a finite set of Boolean relations under `finSuccEquiv`. -/
theorem finSucc_boolean_relation_map {R : Type*} [CommRing R] (n : ℕ) :
    Ideal.map (MvPolynomial.finSuccEquiv R n : MvPolynomial (Fin (n + 1)) R →+*
      Polynomial (MvPolynomial (Fin n) R))
      (finiteBooleanRelationIdeal (n + 1)) =
      polynomialBooleanLiftIdeal (finiteBooleanRelationIdeal n) := by
  let e := MvPolynomial.finSuccEquiv R n
  have hzero :
      e (MvPolynomial.X (0 : Fin (n + 1)) ^ 2 -
          MvPolynomial.X (0 : Fin (n + 1))) =
        (Polynomial.X ^ 2 - Polynomial.X : Polynomial (MvPolynomial (Fin n) R)) := by
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  have hsucc (j : Fin n) :
      e (MvPolynomial.X j.succ ^ 2 - MvPolynomial.X j.succ) =
        Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j) := by
    simp [e, MvPolynomial.finSuccEquiv_X_succ]
  have hfun :
      (fun i : Fin (n + 1) =>
        e (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
        Fin.cons (Polynomial.X ^ 2 - Polynomial.X) (fun j : Fin n =>
          Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simpa using hzero
    · intro j
      simpa using hsucc j
  have hrange :
      e '' Set.range (fun i : Fin (n + 1) =>
          MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
        {Polynomial.X ^ 2 - Polynomial.X} ∪
          Set.range (fun j : Fin n =>
            Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
    calc
      e '' Set.range (fun i : Fin (n + 1) =>
          MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
          Set.range (fun i : Fin (n + 1) =>
            e (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
              ext y
              simp
      _ = Set.range (Fin.cons (Polynomial.X ^ 2 - Polynomial.X) (fun j : Fin n =>
            Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) : Fin (n + 1) → _) := by
              rw [hfun]
      _ = {Polynomial.X ^ 2 - Polynomial.X} ∪
            Set.range (fun j : Fin n =>
              Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
              ext y
              constructor
              · rintro ⟨i, rfl⟩
                refine Fin.cases ?_ ?_ i
                · simp
                · intro j
                  exact Or.inr ⟨j, rfl⟩
              · intro hy
                rcases Set.mem_insert_iff.mp hy with h | ⟨j, hj⟩
                · refine ⟨0, ?_⟩
                  simpa using h.symm
                · refine ⟨j.succ, ?_⟩
                  simpa using hj
  rw [finiteBooleanRelationIdeal, Ideal.map_span]
  change Ideal.span (e '' Set.range (fun i : Fin (n + 1) =>
    MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = _
  rw [hrange]
  rw [polynomialBooleanLiftIdeal, finiteBooleanRelationIdeal, Ideal.map_span]
  have hCimage :
      Set.range (fun j : Fin n =>
        (Polynomial.C : MvPolynomial (Fin n) R →+*
          Polynomial (MvPolynomial (Fin n) R))
          (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) =
        (Polynomial.C : MvPolynomial (Fin n) R →+*
          Polynomial (MvPolynomial (Fin n) R)) '' Set.range (fun j : Fin n =>
          MvPolynomial.X j ^ 2 - MvPolynomial.X j) := by
    ext y
    simp [Set.mem_image, Set.mem_range]
  rw [hCimage, Ideal.span_union, sup_comm]

def evalBooleanAux {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

@[irreducible] noncomputable def evalBooleanProof {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Bool) (p : MvPolynomial (Fin n) R) : R :=
  MvPolynomial.eval (fun i => evalBooleanAux (a i)) p

theorem evalBoolean_finSucc {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Bool) (b : Bool) (p : MvPolynomial (Fin (n + 1)) R) :
    evalBooleanProof a
      (Polynomial.eval (MvPolynomial.C (evalBooleanAux b))
        (MvPolynomial.finSuccEquiv R n p)) =
      evalBooleanProof (Fin.cases b a) p := by
  unfold evalBooleanProof
  change     MvPolynomial.eval (fun i => evalBooleanAux (R := R) (a i))
      (Polynomial.eval (MvPolynomial.C (evalBooleanAux (R := R) b))
        (MvPolynomial.finSuccEquiv R n p)) =
    MvPolynomial.eval (fun i => evalBooleanAux (R := R) (Fin.cases b a i)) p
  have hrec := MvPolynomial.eval_polynomial_eval_finSuccEquiv
    (x := fun i => evalBooleanAux (R := R) (a i)) p
    (MvPolynomial.C (evalBooleanAux (R := R) b))
  have hconst :
      MvPolynomial.eval (fun i => evalBooleanAux (R := R) (a i))
        (MvPolynomial.C (evalBooleanAux (R := R) b)) = evalBooleanAux (R := R) b := by
    simp
  have hvec :
      Fin.cases (evalBooleanAux (R := R) b)
        (fun i => evalBooleanAux (R := R) (a i)) =
        (fun i => evalBooleanAux (R := R) (Fin.cases b a i)) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  rw [hconst, hvec] at hrec
  exact hrec

set_option maxHeartbeats 1000000 in
theorem finite_boolean_ideal_criterion {R : Type*} [CommRing R] :
    ∀ n (p : MvPolynomial (Fin n) R),
      p ∈ finiteBooleanRelationIdeal n ↔
        ∀ a : Fin n → Bool, evalBooleanProof a p = 0 := by
  intro n
  induction n with
  | zero =>
      intro p
      let a0 : Fin 0 → Bool := fun i => Fin.elim0 i
      have hinj : Function.Injective
          (MvPolynomial.eval (fun i => evalBooleanAux (R := R) (a0 i))) := by
        have hAlg : Function.Injective (algebraMap R R) := fun _ _ h => h
        have h :=
          (MvPolynomial.aeval_injective_iff_of_isEmpty
            (f := fun i : Fin 0 => evalBooleanAux (a0 i))).2 hAlg
        simpa only [MvPolynomial.aeval_eq_eval] using h
      constructor
      · intro hp a
        have hp0 : p = 0 := by
          simpa [finiteBooleanRelationIdeal] using hp
        simp [evalBooleanProof, hp0]
      · intro h
        have hval : MvPolynomial.eval (fun i => evalBooleanAux (a0 i)) p = 0 := by
          simpa [evalBooleanProof] using h a0
        have hp0 : p = 0 := hinj (by simpa using hval)
        simp [finiteBooleanRelationIdeal, hp0]
  | succ n ih =>
      intro p
      let e := MvPolynomial.finSuccEquiv R n
      have hcomap :
          Ideal.comap (e : MvPolynomial (Fin (n + 1)) R →+*
            Polynomial (MvPolynomial (Fin n) R))
            (Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
              Polynomial (MvPolynomial (Fin n) R))
              (finiteBooleanRelationIdeal (n + 1))) =
            finiteBooleanRelationIdeal (n + 1) :=
        Ideal.comap_map_of_bijective _ e.bijective
      have hmem : p ∈ finiteBooleanRelationIdeal (n + 1) ↔
          e p ∈ Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
            Polynomial (MvPolynomial (Fin n) R))
            (finiteBooleanRelationIdeal (n + 1)) := by
        constructor
        · intro hp
          have hc : p ∈ Ideal.comap
              (e : MvPolynomial (Fin (n + 1)) R →+*
                Polynomial (MvPolynomial (Fin n) R))
              (Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
                Polynomial (MvPolynomial (Fin n) R))
                (finiteBooleanRelationIdeal (n + 1))) := by
            rw [hcomap]
            exact hp
          exact Ideal.mem_comap.mp hc
        · intro hp
          have hc : p ∈ Ideal.comap
              (e : MvPolynomial (Fin (n + 1)) R →+*
                Polynomial (MvPolynomial (Fin n) R))
              (Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
                Polynomial (MvPolynomial (Fin n) R))
                (finiteBooleanRelationIdeal (n + 1))) := Ideal.mem_comap.mpr hp
          rw [hcomap] at hc
          exact hc
      have hstep : p ∈ finiteBooleanRelationIdeal (n + 1) ↔
          Polynomial.eval 0 (e p) ∈ finiteBooleanRelationIdeal n ∧
          Polynomial.eval 1 (e p) ∈ finiteBooleanRelationIdeal n := by
        rw [hmem, finSucc_boolean_relation_map]
        exact polynomial_boolean_ideal_lift_criterion
          (finiteBooleanRelationIdeal n) (e p)
      have hfalse (a : Fin n → Bool) :
          evalBooleanProof a (Polynomial.eval 0 (e p)) = 0 ↔
          evalBooleanProof (Fin.cases false a) p = 0 := by
        constructor
        · intro h
          have hs : evalBooleanProof a
              (Polynomial.eval (MvPolynomial.C (evalBooleanAux false)) (e p)) = 0 := by
            simpa [evalBooleanAux] using h
          rw [evalBoolean_finSucc (a := a) (b := false) (p := p)] at hs
          exact hs
        · intro h
          rw [← evalBoolean_finSucc (a := a) (b := false) (p := p)] at h
          simpa [evalBooleanAux] using h
      have htrue (a : Fin n → Bool) :
          evalBooleanProof a (Polynomial.eval 1 (e p)) = 0 ↔
          evalBooleanProof (Fin.cases true a) p = 0 := by
        constructor
        · intro h
          have hs : evalBooleanProof a
              (Polynomial.eval (MvPolynomial.C (evalBooleanAux true)) (e p)) = 0 := by
            simpa [evalBooleanAux] using h
          rw [evalBoolean_finSucc (a := a) (b := true) (p := p)] at hs
          exact hs
        · intro h
          rw [← evalBoolean_finSucc (a := a) (b := true) (p := p)] at h
          simpa [evalBooleanAux] using h
      have hdecomp (b : Fin (n + 1) → Bool) :
          b = Fin.cases (b 0) (fun i => b i.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          rfl
      have hassign :
          (∀ a : Fin n → Bool,
            evalBooleanProof a (Polynomial.eval 0 (e p)) = 0 ∧
            evalBooleanProof a (Polynomial.eval 1 (e p)) = 0) ↔
          (∀ b : Fin (n + 1) → Bool, evalBooleanProof b p = 0) := by
        constructor
        · intro h b
          let a : Fin n → Bool := fun i => b i.succ
          cases hb : b 0 with
          | false =>
              have hb' : b = Fin.cases false a := by
                simpa [a, hb] using hdecomp b
              rw [hb']
              exact (hfalse a).mp (h a).1
          | true =>
              have hb' : b = Fin.cases true a := by
                simpa [a, hb] using hdecomp b
              rw [hb']
              exact (htrue a).mp (h a).2
        · intro h a
          constructor
          · exact (hfalse a).mpr (h (Fin.cases false a))
          · exact (htrue a).mpr (h (Fin.cases true a))
      constructor
      · intro hp
        have h := hstep.mp hp
        apply hassign.mp
        intro a
        exact ⟨(ih (Polynomial.eval 0 (e p))).mp h.1 a,
          (ih (Polynomial.eval 1 (e p))).mp h.2 a⟩
      · intro h
        have h' := hassign.mpr h
        apply hstep.mpr
        exact ⟨(ih (Polynomial.eval 0 (e p))).mpr (fun a => (h' a).1),
          (ih (Polynomial.eval 1 (e p))).mpr (fun a => (h' a).2)⟩

theorem finite_selected_slots_residual_criterion {R : Type*} [CommRing R]
    {τ : Type*} (k : ℕ)
    (p : MvPolynomial (Fin k) (MvPolynomial τ R)) :
    p ∈ finiteBooleanRelationIdeal k ↔
      ∀ a : Fin k → Bool, evalBooleanProof a p = 0 :=
  finite_boolean_ideal_criterion (R := MvPolynomial τ R) k p

/-- In characteristic two, a Boolean value is a root of `Y^2 + Y`. -/
theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := by decide

theorem bitCode_root (b : Bool) : bitCode b ^ 2 + bitCode b = 0 := by
  cases b <;> simp [bitCode, one_add_one_zmod_two]

theorem literalFalsifierFactor_eval {n : ℕ} (a : Fin n → Bool) (l : Literal n) :
    MvPolynomial.eval (fun i => bitCode (a i)) (literalFalsifierFactor l) =
      if literalSatisfied a l then 0 else 1 := by
  classical
  cases hbit : a l.1 <;> cases hsign : l.2 <;>
    simp [literalFalsifierFactor, literalSatisfied, bitCode, hbit, hsign,
      one_add_one_zmod_two]

theorem clauseFalsifier_eval {n : ℕ} (a : Fin n → Bool) (c : List (Literal n)) :
    MvPolynomial.eval (fun i => bitCode (a i)) (clauseFalsifier c) =
      if clauseSatisfied a c then 0 else 1 := by
  classical
  induction c with
  | nil => simp [clauseFalsifier, clauseSatisfied]
  | cons l ls ih =>
      rw [clauseFalsifier, MvPolynomial.eval_mul, literalFalsifierFactor_eval, ih]
      by_cases hs : literalSatisfied a l <;> simp [clauseSatisfied, hs]

theorem cnfIndicator_factor_eval {n : ℕ} (a : Fin n → Bool) (c : List (Literal n)) :
    MvPolynomial.eval (fun i => bitCode (a i)) (1 + clauseFalsifier c) =
      if clauseSatisfied a c then 1 else 0 := by
  classical
  rw [map_add, map_one, clauseFalsifier_eval]
  by_cases hs : clauseSatisfied a c <;> simp [hs, one_add_one_zmod_two]

theorem cnfIndicator_eval {n : ℕ} (a : Fin n → Bool) (f : CNF n) :
    MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f) =
      if cnfSatisfied a f then 1 else 0 := by
  classical
  induction f with
  | nil => simp [cnfIndicator, cnfSatisfied]
  | cons c cs ih =>
      rw [cnfIndicator, MvPolynomial.eval_mul, cnfIndicator_factor_eval, ih]
      by_cases hc : clauseSatisfied a c <;>
        by_cases hcs : cnfSatisfied a cs <;>
        simp [cnfSatisfied, hc, hcs]

theorem cnfIndicator_eval_eq_one_iff {n : ℕ} (a : Fin n → Bool) (f : CNF n) :
    MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f) = 1 ↔
      cnfSatisfied a f := by
  rw [cnfIndicator_eval]
  by_cases h : cnfSatisfied a f <;> simp [h]

theorem cnfIndicator_eval_eq_zero_iff {n : ℕ} (a : Fin n → Bool) (f : CNF n) :
    MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f) = 0 ↔
      ¬ cnfSatisfied a f := by
  rw [cnfIndicator_eval]
  by_cases h : cnfSatisfied a f <;> simp [h]

theorem slotHardnessPolynomial_boolean_cube_vanishes {n : ℕ} (f : CNF n)
    (a : Fin n ⊕ PUnit.{1} → Bool) :
    MvPolynomial.eval (fun i => bitCode (a i)) (slotHardnessPolynomial f) = 0 := by
  have hy : MvPolynomial.eval (fun i => bitCode (a i))
      (MvPolynomial.X (Sum.inr PUnit.unit) ^ 2 +
        MvPolynomial.X (Sum.inr PUnit.unit)) = 0 := by
    simp only [map_add, map_pow, MvPolynomial.eval_X]
    exact bitCode_root (a (Sum.inr PUnit.unit))
  rw [slotHardnessPolynomial, MvPolynomial.eval_mul, hy]
  simp

theorem sumAlgEquiv_slotHardnessPolynomial {n : ℕ} (f : CNF n) :
    MvPolynomial.sumAlgEquiv (ZMod 2) (Fin n) PUnit.{1}
      (slotHardnessPolynomial f) = slotHardnessNestedPolynomial f := by
  classical
  let e := MvPolynomial.sumAlgEquiv (ZMod 2) (Fin n) PUnit.{1}
  have hq : e (MvPolynomial.rename Sum.inl (cnfIndicator f)) =
      clauseIndicatorLift f := by
    have h := congrArg (fun g => g (cnfIndicator f))
      (MvPolynomial.sumAlgEquiv_comp_rename_inl
        (R := ZMod 2) (S₁ := Fin n) (S₂ := PUnit.{1}))
    simpa [clauseIndicatorLift] using h
  change e ((MvPolynomial.X (Sum.inr PUnit.unit) ^ 2 +
      MvPolynomial.X (Sum.inr PUnit.unit)) *
      MvPolynomial.rename Sum.inl (cnfIndicator f)) = _
  rw [map_mul, map_add, map_pow, MvPolynomial.sumAlgEquiv_X_inr, hq]
  simp [slotHardnessNestedPolynomial, freshDefect]

theorem clauseIndicatorLift_eval {n : ℕ} (a : Fin n → Bool) (f : CNF n) :
    MvPolynomial.eval (fun i => MvPolynomial.C (bitCode (a i)))
      (clauseIndicatorLift (n := n) f) =
        MvPolynomial.C (MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f)) := by
  let f₀ : ZMod 2 →+* MvPolynomial PUnit.{1} (ZMod 2) :=
    algebraMap (ZMod 2) (MvPolynomial PUnit.{1} (ZMod 2))
  calc
    MvPolynomial.eval (fun i => MvPolynomial.C (bitCode (a i)))
        (clauseIndicatorLift f) =
          MvPolynomial.eval₂ f₀ (fun i => f₀ (bitCode (a i))) (cnfIndicator f) := by
            simp [clauseIndicatorLift, f₀, MvPolynomial.eval_map]
    _ = f₀ (MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f)) := by
          symm
          exact MvPolynomial.eval₂_comp f₀ (fun i => bitCode (a i)) (cnfIndicator f)
    _ = MvPolynomial.C (MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f)) := rfl

theorem slotHardness_remainder_formula {n : ℕ} (a : Fin n → Bool) (f : CNF n) :
    MvPolynomial.eval (fun i => MvPolynomial.C (bitCode (a i)))
      (slotHardnessNestedPolynomial f) = freshDefect * MvPolynomial.C
        (MvPolynomial.eval (fun i => bitCode (a i)) (cnfIndicator f)) := by
  rw [slotHardnessNestedPolynomial, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    clauseIndicatorLift_eval]

theorem freshDefect_ne_zero : freshDefect ≠ 0 := by
  classical
  have hcoeff :
      MvPolynomial.coeff (Finsupp.single PUnit.unit 2) freshDefect = 1 := by
    simp [freshDefect, MvPolynomial.coeff_add, MvPolynomial.coeff_X_pow]
  intro h
  have h' := congrArg (MvPolynomial.coeff (Finsupp.single PUnit.unit 2)) h
  rw [hcoeff] at h'
  exact one_ne_zero h'

theorem slotHardness_remainder_zero_iff {n : ℕ} (a : Fin n → Bool) (f : CNF n) :
    MvPolynomial.eval (fun i => MvPolynomial.C (bitCode (a i)))
        (slotHardnessNestedPolynomial f) = 0 ↔
      ¬ cnfSatisfied a f := by
  rw [slotHardness_remainder_formula, cnfIndicator_eval]
  by_cases hs : cnfSatisfied a f
  · simp [hs, freshDefect_ne_zero]
  · simp [hs]

theorem all_slotHardness_remainders_zero_iff_unsat {n : ℕ} (f : CNF n) :
    (∀ a : Fin n → Bool,
      MvPolynomial.eval (fun i => MvPolynomial.C (bitCode (a i)))
        (slotHardnessNestedPolynomial f) = 0) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f := by
  constructor
  · intro h hsat
    rcases hsat with ⟨a, ha⟩
    exact (slotHardness_remainder_zero_iff a f).mp (h a) ha
  · intro h a
    exact (slotHardness_remainder_zero_iff a f).mpr (fun ha => h ⟨a, ha⟩)

theorem slotHardnessNested_mem_iff_unsat {n : ℕ} (f : CNF n) :
    slotHardnessNestedPolynomial f ∈ finiteBooleanRelationIdeal n ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f := by
  rw [finite_selected_slots_residual_criterion
    (R := ZMod 2) (τ := PUnit.{1}) (k := n)
    (p := slotHardnessNestedPolynomial f)]
  simpa [evalBooleanProof, evalBooleanAux, bitCode] using
    (all_slotHardness_remainders_zero_iff_unsat f)

theorem slotHardnessSelectedIdeal_map_eq_target {n : ℕ} :
    Ideal.map (MvPolynomial.sumAlgEquiv (ZMod 2) (Fin n) PUnit.{1}).symm.toRingHom
      (finiteBooleanRelationIdeal n) = slotHardnessSelectedIdeal (n := n) := by
  classical
  let e := MvPolynomial.sumAlgEquiv (ZMod 2) (Fin n) PUnit.{1}
  have hgen (i : Fin n) :
      e.symm (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
        MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i) := by
    simp [e, MvPolynomial.sumAlgEquiv_symm_X]
  have hset :
      Set.range (fun i : Fin n => e.symm (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
        Set.range (fun i : Fin n =>
          MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change e.symm (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∈
        Set.range (fun j : Fin n =>
          MvPolynomial.X (Sum.inl j) ^ 2 - MvPolynomial.X (Sum.inl j))
      rw [hgen]
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hgen i⟩
  have himage :
      e.symm.toRingHom '' Set.range (fun i : Fin n =>
          MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
        Set.range (fun i : Fin n => e.symm (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases hy with ⟨i, rfl⟩
      exact ⟨i, hxy⟩
    · rintro ⟨i, hxeq⟩
      exact ⟨MvPolynomial.X i ^ 2 - MvPolynomial.X i, ⟨i, rfl⟩, hxeq⟩
  change Ideal.map e.symm.toRingHom
      (Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
    Ideal.span (Set.range fun i : Fin n =>
      MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i))
  rw [Ideal.map_span, himage, hset]

theorem slotHardnessPolynomial_mem_iff_unsat {n : ℕ} (f : CNF n) :
    slotHardnessPolynomial f ∈ slotHardnessSelectedIdeal (n := n) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f := by
  let e := MvPolynomial.sumAlgEquiv (ZMod 2) (Fin n) PUnit.{1}
  have hmem : slotHardnessPolynomial f ∈ slotHardnessSelectedIdeal (n := n) ↔
      e (slotHardnessPolynomial f) ∈ finiteBooleanRelationIdeal n := by
    rw [← slotHardnessSelectedIdeal_map_eq_target]
    change slotHardnessPolynomial f ∈
        Ideal.map e.symm.toRingHom (finiteBooleanRelationIdeal n) ↔ _
    constructor
    · intro hp
      rcases (Ideal.mem_map_iff_of_surjective (f := e.symm.toRingHom)
          (hf := e.symm.surjective)).mp hp with ⟨q, hq, hqp⟩
      have hqeq : q = e (slotHardnessPolynomial f) := by
        have h := congrArg e hqp
        simpa using h
      simpa [hqeq] using hq
    · intro hp
      have hm := Ideal.mem_map_of_mem e.symm.toRingHom hp
      simpa using hm
  rw [hmem, sumAlgEquiv_slotHardnessPolynomial]
  exact slotHardnessNested_mem_iff_unsat f

/-- Evaluating a source polynomial at `B` and at zero differs by an element of
the ideal generated by the `B i`. -/
theorem eval_sub_eval_zero_mem {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (B : ι → A) (p : MvPolynomial ι A) :
    MvPolynomial.eval B p -
      MvPolynomial.eval (fun _ : ι => (0 : A)) p ∈ Ideal.span (Set.range B) := by
  let I : Ideal A := Ideal.span (Set.range B)
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using I.add_mem hp hq
  | mul_X p i hp =>
      have hBi : B i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      have hmul : MvPolynomial.eval B p * B i ∈ I := I.mul_mem_left _ hBi
      simpa only [map_mul, MvPolynomial.eval_X, zero_mul, mul_zero, sub_zero] using hmul

/-- A Boolean-slot ideal membership is exactly the existence of a source
polynomial vanishing at zero and specializing to the target at the slot values. -/
theorem ideal_span_iff_multivariate_source_repair {A ι : Type*} [CommRing A]
    [Fintype ι] [DecidableEq ι] (B : ι → A) (P : A) :
    P ∈ Ideal.span (Set.range B) ↔
      ∃ repair : MvPolynomial ι A,
        MvPolynomial.eval (fun _ : ι => (0 : A)) repair = 0 ∧
        MvPolynomial.eval B repair = P := by
  constructor
  · intro hP
    rcases (Ideal.mem_span_range_iff_exists_fun (x := P) (v := B)).mp hP with
      ⟨c, hc⟩
    let repair : MvPolynomial ι A :=
      ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i
    refine ⟨repair, ?_, ?_⟩
    · simp [repair]
    · simpa [repair] using hc
  · rintro ⟨repair, hzero, hB⟩
    have h := eval_sub_eval_zero_mem B repair
    rw [hB, hzero] at h
    simpa using h

theorem slotHardnessRepairExists_iff_unsat {n : ℕ} (f : CNF n) :
    (∃ repair : MvPolynomial (Fin n)
          (MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2)),
        MvPolynomial.eval (fun _ : Fin n =>
          (0 : MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2))) repair = 0 ∧
        MvPolynomial.eval (fun i =>
          MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i)) repair =
            slotHardnessPolynomial f) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f := by
  have hrepair :=
    (ideal_span_iff_multivariate_source_repair
      (B := fun i : Fin n =>
        MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i))
      (P := slotHardnessPolynomial f)).symm
  have hselected :
      slotHardnessPolynomial f ∈ slotHardnessSelectedIdeal (n := n) ↔
        (∃ repair : MvPolynomial (Fin n)
          (MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2)),
        MvPolynomial.eval (fun _ : Fin n =>
          (0 : MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2))) repair = 0 ∧
        MvPolynomial.eval (fun i =>
          MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i)) repair =
            slotHardnessPolynomial f) := by
    simpa [slotHardnessSelectedIdeal] using hrepair.symm
  exact hselected.symm.trans (slotHardnessPolynomial_mem_iff_unsat f)

theorem solution {n : ℕ} (f : CNF n) :
    (∀ a : Fin n ⊕ PUnit.{1} → Bool,
      MvPolynomial.eval (fun i => bitCode (a i)) (slotHardnessPolynomial f) = 0) ∧
    (slotHardnessPolynomial f ∈ slotHardnessSelectedIdeal (n := n) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f) ∧
    ((∃ repair : MvPolynomial (Fin n)
          (MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2)),
        MvPolynomial.eval (fun _ : Fin n =>
          (0 : MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2))) repair = 0 ∧
        MvPolynomial.eval (fun i =>
          MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i)) repair =
            slotHardnessPolynomial f) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f) := by
  exact ⟨slotHardnessPolynomial_boolean_cube_vanishes f,
    slotHardnessPolynomial_mem_iff_unsat f,
    slotHardnessRepairExists_iff_unsat f⟩

#print axioms solution

end SlotRepairHardness

open SlotRepairHardness

theorem solution {n : ℕ} (f : CNF n) :
    (∀ a : Fin n ⊕ PUnit.{1} → Bool,
      MvPolynomial.eval (fun i => bitCode (a i)) (slotHardnessPolynomial f) = 0) ∧
    (slotHardnessPolynomial f ∈ slotHardnessSelectedIdeal (n := n) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f) ∧
    ((∃ repair : MvPolynomial (Fin n)
          (MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2)),
        MvPolynomial.eval (fun _ : Fin n =>
          (0 : MvPolynomial (Fin n ⊕ PUnit.{1}) (ZMod 2))) repair = 0 ∧
        MvPolynomial.eval (fun i =>
          MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i)) repair =
            slotHardnessPolynomial f) ↔
      ¬ ∃ a : Fin n → Bool, cnfSatisfied a f) :=
  SlotRepairHardness.solution f

#print axioms solution
