-- Prove2me | solution 1 for P06_InertPaddingPreservesIPSDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:41:38.626508+00:00
-- url     : https://prove2.me/submissions/aedb1eb1-e4d2-46f1-a40d-24f20559c4f4

import Definitions.hex_20.hex_e4.Def_P06_InertPaddingModel

namespace InertIPS
open scoped BigOperators
noncomputable section
variable {Old Fresh : Type*}

theorem freshOne_includeOld (p : Poly Old) :
    @freshOne Old Fresh (@includeOld Old Fresh p) = p := by
  change MvPolynomial.aeval
      (fun v : Sum Old Fresh => match v with
        | Sum.inl i => MvPolynomial.X i
        | Sum.inr _ => (1 : Poly Old))
      (MvPolynomial.rename Sum.inl p) = p
  rw [MvPolynomial.aeval_rename, Function.comp_def,
    MvPolynomial.aeval_X_left_apply]

theorem totalDegree_aeval_monomial_le {V W : Type*} (g : V → Poly W)
    (hg : ∀ v, (g v).totalDegree ≤ 1) (d : V →₀ ℕ) (a : ZMod 2) :
    (MvPolynomial.aeval g (MvPolynomial.monomial d a)).totalDegree ≤
      d.sum fun _ e => e := by
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap (ZMod 2) (Poly W) a *
        d.prod fun v e => g v ^ e).totalDegree
        ≤ (algebraMap (ZMod 2) (Poly W) a).totalDegree +
          (d.prod fun v e => g v ^ e).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ = (d.prod fun v e => g v ^ e).totalDegree := by simp
    _ ≤ ∑ v ∈ d.support, (g v ^ d v).totalDegree := by
          simpa [Finsupp.prod] using
            (MvPolynomial.totalDegree_finsetProd d.support
              (fun v => g v ^ d v))
    _ ≤ ∑ v ∈ d.support, d v := by
          apply Finset.sum_le_sum
          intro v hv
          calc
            (g v ^ d v).totalDegree ≤ d v * (g v).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ ≤ d v := by
              simpa using Nat.mul_le_mul_left (d v) (hg v)
    _ = d.sum fun _ e => e := by
          simp [Finsupp.sum]

/-- Substitution whose variable images have degree at most one cannot increase
total degree. -/
theorem totalDegree_aeval_le {V W : Type*} (g : V → Poly W)
    (hg : ∀ v, (g v).totalDegree ≤ 1) (p : Poly V) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  calc
    (∑ d ∈ p.support,
        MvPolynomial.aeval g (MvPolynomial.monomial d (MvPolynomial.coeff d p))).totalDegree
        ≤ Finset.sup p.support (fun d =>
          (MvPolynomial.aeval g (MvPolynomial.monomial d (MvPolynomial.coeff d p))).totalDegree) :=
          MvPolynomial.totalDegree_finsetSum p.support _
    _ ≤ p.totalDegree := by
      apply Finset.sup_le
      intro d hd
      exact (totalDegree_aeval_monomial_le g hg d _).trans
        (MvPolynomial.le_totalDegree hd)


theorem embedSemantic_zero {I J : Type*} (C : Poly (OldCertVar Old I))
    (h : semanticZero C) :
    newExtendedZero (embedSemanticCert (Old := Old) (Fresh := Fresh)
      (I := I) (J := J) C) = 0 := by
  let lift : Poly Old →ₐ[ZMod 2] Poly (Sum Old Fresh) :=
    MvPolynomial.aeval (fun x : Old => MvPolynomial.X (Sum.inl x))
  change MvPolynomial.aeval (newZeroSubstitution (I := I) (J := J))
      (MvPolynomial.rename
        (fun v : OldCertVar Old I =>
          match v with
          | Sum.inl x => Sum.inl (Sum.inl x)
          | Sum.inr i => Sum.inr (Sum.inl i)) C) = 0
  rw [MvPolynomial.aeval_rename]
  have hmap : (newZeroSubstitution (I := I) (J := J) ∘
      (fun v : OldCertVar Old I =>
        match v with
        | Sum.inl x => Sum.inl (Sum.inl x)
        | Sum.inr i => Sum.inr (Sum.inl i))) =
      fun v => lift (zeroSubstitution (V := Old) (I := I) v) := by
    funext v
    cases v with
    | inl x => simp [newZeroSubstitution, lift, zeroSubstitution]
    | inr i => simp [newZeroSubstitution, lift, zeroSubstitution]
  rw [hmap, ← MvPolynomial.comp_aeval_apply]
  change lift (MvPolynomial.aeval (zeroSubstitution (V := Old) (I := I)) C) = 0
  rw [show MvPolynomial.aeval (zeroSubstitution (V := Old) (I := I)) C = 0 from h]
  simp

theorem embedSemantic_native {I J : Type*} (old : I → Poly Old)
    (added : J → Poly (Sum Old Fresh))
    (C : Poly (OldCertVar Old I)) (h : semanticNative old C) :
    newExtendedNative old added
      (embedSemanticCert (Old := Old) (Fresh := Fresh) (I := I) (J := J) C) = 1 := by
  let lift : Poly Old →ₐ[ZMod 2] Poly (Sum Old Fresh) :=
    MvPolynomial.aeval (fun x : Old => MvPolynomial.X (Sum.inl x))
  change MvPolynomial.aeval (newNativeSubstitution old added)
      (MvPolynomial.rename
        (fun v : OldCertVar Old I =>
          match v with
          | Sum.inl x => Sum.inl (Sum.inl x)
          | Sum.inr i => Sum.inr (Sum.inl i)) C) = 1
  rw [MvPolynomial.aeval_rename]
  have hmap : (newNativeSubstitution old added ∘
      (fun v : OldCertVar Old I =>
        match v with
        | Sum.inl x => Sum.inl (Sum.inl x)
        | Sum.inr i => Sum.inr (Sum.inl i))) =
      fun v => lift (nativeSubstitution old v) := by
    funext v
    cases v with
    | inl x => simp [newNativeSubstitution, nativeSubstitution, lift]
    | inr i => simp [newNativeSubstitution, nativeSubstitution, extendedSources,
        includeOld, lift, MvPolynomial.rename_eq_aeval, Function.comp_def]
  rw [hmap, ← MvPolynomial.comp_aeval_apply]
  change lift (MvPolynomial.aeval (nativeSubstitution old) C) = 1
  change MvPolynomial.aeval (nativeSubstitution old) C = 1 at h
  rw [h]
  simp [lift]

def newSemanticCert {I J : Type*} (old : I → Poly Old)
    (added : J → Poly (Sum Old Fresh))
    (C : Poly (NewCertVar Old Fresh I J)) : Prop :=
  newExtendedZero C = 0 ∧ newExtendedNative old added C = 1

def freshOneHom : Poly (Sum Old Fresh) →ₐ[ZMod 2] Poly Old :=
  MvPolynomial.aeval (fun v : Sum Old Fresh =>
    match v with
    | Sum.inl x => MvPolynomial.X x
    | Sum.inr _ => 1)

theorem restrictSemantic_zero {I J : Type*}
    (C : Poly (NewCertVar Old Fresh I J))
    (hzero : newExtendedZero C = 0) :
    oldRestrictedZero (restrictSemanticCert C) = 0 := by
  let oldZeroHom : Poly (OldCertVar Old I) →ₐ[ZMod 2] Poly Old :=
    MvPolynomial.aeval (zeroSubstitution (V := Old) (I := I))
  have hleft := MvPolynomial.comp_aeval_apply (f := restrictSubstitution)
    oldZeroHom C
  have hright := MvPolynomial.comp_aeval_apply
    (f := newZeroSubstitution (I := I) (J := J)) freshOneHom C
  have hmaps :
      (fun v : NewCertVar Old Fresh I J =>
        oldZeroHom (restrictSubstitution (I := I) (J := J) v)) =
      (fun v : NewCertVar Old Fresh I J =>
        freshOneHom (newZeroSubstitution (I := I) (J := J) v)) := by
    funext v
    cases v with
    | inl v =>
        cases v with
        | inl x => simp [oldZeroHom, restrictSubstitution, zeroSubstitution,
            freshOneHom, newZeroSubstitution]
        | inr f => simp [oldZeroHom, restrictSubstitution, zeroSubstitution,
            freshOneHom, newZeroSubstitution]
    | inr v =>
        cases v with
        | inl i => simp [oldZeroHom, restrictSubstitution, zeroSubstitution,
            freshOneHom, newZeroSubstitution]
        | inr j => simp [oldZeroHom, restrictSubstitution, zeroSubstitution,
            freshOneHom, newZeroSubstitution]
  calc
    oldRestrictedZero (restrictSemanticCert C) =
        oldZeroHom (MvPolynomial.aeval restrictSubstitution C) := rfl
    _ = MvPolynomial.aeval
        (fun v => oldZeroHom (restrictSubstitution (I := I) (J := J) v)) C := hleft
    _ = MvPolynomial.aeval
        (fun v => freshOneHom (newZeroSubstitution (I := I) (J := J) v)) C := by
          rw [hmaps]
    _ = freshOneHom (newExtendedZero C) := hright.symm
    _ = 0 := by rw [hzero]; simp [freshOneHom]

theorem restrictSemantic_native {I J : Type*}
    (old : I → Poly Old) (added : J → Poly (Sum Old Fresh))
    (C : Poly (NewCertVar Old Fresh I J))
    (hadded : ∀ j, freshOne (added j) = 0)
    (hnative : newExtendedNative old added C = 1) :
    oldRestrictedNative old (restrictSemanticCert C) = 1 := by
  let oldNativeHom : Poly (OldCertVar Old I) →ₐ[ZMod 2] Poly Old :=
    MvPolynomial.aeval (nativeSubstitution old)
  have hleft := MvPolynomial.comp_aeval_apply (f := restrictSubstitution)
    oldNativeHom C
  have hright := MvPolynomial.comp_aeval_apply
    (f := newNativeSubstitution old added) freshOneHom C
  have hmaps :
      (fun v : NewCertVar Old Fresh I J =>
        oldNativeHom (restrictSubstitution (I := I) (J := J) v)) =
      (fun v : NewCertVar Old Fresh I J =>
        freshOneHom (newNativeSubstitution old added v)) := by
    funext v
    cases v with
    | inl v =>
        cases v with
        | inl x => simp [oldNativeHom, restrictSubstitution, nativeSubstitution,
            freshOneHom, newNativeSubstitution, freshOne]
        | inr f => simp [oldNativeHom, restrictSubstitution, nativeSubstitution,
            freshOneHom, newNativeSubstitution, freshOne]
    | inr slot =>
        cases slot with
        | inl i =>
            calc
              oldNativeHom (MvPolynomial.X (Sum.inr i)) = old i := by
                simp [oldNativeHom, nativeSubstitution]
              _ = freshOneHom (includeOld (old i)) := by
                change old i = freshOne (includeOld (old i))
                exact (freshOne_includeOld (Old := Old) (Fresh := Fresh) (old i)).symm
        | inr j =>
            have hj := hadded j
            change freshOneHom (added j) = 0 at hj
            change 0 = freshOneHom (added j)
            exact hj.symm
  calc
    oldRestrictedNative old (restrictSemanticCert C) =
        oldNativeHom (MvPolynomial.aeval restrictSubstitution C) := rfl
    _ = MvPolynomial.aeval
        (fun v => oldNativeHom (restrictSubstitution (I := I) (J := J) v)) C := hleft
    _ = MvPolynomial.aeval
        (fun v => freshOneHom (newNativeSubstitution old added v)) C := by
          rw [hmaps]
    _ = freshOneHom (newExtendedNative old added C) := hright.symm
    _ = 1 := by rw [hnative]; simp [freshOneHom]

set_option maxHeartbeats 1000000 in
theorem restrictSemanticCert_valid {I J : Type*}
    (old : I → Poly Old) (added : J → Poly (Sum Old Fresh))
    (C : Poly (NewCertVar Old Fresh I J))
    (hadded : ∀ j, freshOne (added j) = 0)
    (hC : newSemanticCert old added C) :
    semanticCert old (restrictSemanticCert C) := by
  exact ⟨restrictSemantic_zero C hC.1,
    restrictSemantic_native old added C hadded hC.2⟩

theorem totalDegree_embedSemanticCert_le {I J : Type*}
    (C : Poly (OldCertVar Old I)) :
    (embedSemanticCert (Old := Old) (Fresh := Fresh) (I := I) (J := J) C).totalDegree
      ≤ C.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ _

set_option maxHeartbeats 1000000 in
theorem totalDegree_restrictSemanticCert_le {I J : Type*}
    (C : Poly (NewCertVar Old Fresh I J)) :
    (restrictSemanticCert C).totalDegree ≤ C.totalDegree := by
  apply totalDegree_aeval_le
  intro v
  cases v with
  | inl v =>
      cases v <;> simp [restrictSubstitution]
  | inr v =>
      cases v <;> simp [restrictSubstitution]

theorem minimumSemanticDegree_spec {V I : Type*} (src : I → Poly V)
    (hex : ∃ C : Poly (Sum V I), semanticCert src C) :
    ∃ C : Poly (Sum V I), semanticCert src C ∧
      C.totalDegree ≤ minimumSemanticDegree src hex := by
  classical
  unfold minimumSemanticDegree
  exact Nat.find_spec (show ∃ n, ∃ C : Poly (Sum V I),
      semanticCert src C ∧ C.totalDegree ≤ n from by
    obtain ⟨C, hC⟩ := hex
    exact ⟨C.totalDegree, C, hC, le_rfl⟩)

theorem minimumSemanticDegree_le_of_bound {V I : Type*} (src : I → Poly V)
    (hex : ∃ C : Poly (Sum V I), semanticCert src C)
    (n : ℕ) (C : Poly (Sum V I)) (hC : semanticCert src C)
    (hdegree : C.totalDegree ≤ n) :
    minimumSemanticDegree src hex ≤ n := by
  classical
  unfold minimumSemanticDegree
  exact Nat.find_min' (show ∃ n, ∃ C : Poly (Sum V I),
      semanticCert src C ∧ C.totalDegree ≤ n from by
    obtain ⟨C, hC⟩ := hex
    exact ⟨C.totalDegree, C, hC, le_rfl⟩) ⟨C, hC, hdegree⟩

set_option maxHeartbeats 1000000 in
theorem minimum_semantic_degree_inert_extension {I J : Type*}
    (old : I → Poly Old) (added : J → Poly (Sum Old Fresh))
    (hadded : ∀ j, freshOne (added j) = 0)
    (hold : ∃ C : Poly (OldCertVar Old I), semanticCert old C)
    (hnew : ∃ C : Poly (NewCertVar Old Fresh I J),
      semanticCert (extendedSources old added) C) :
    minimumSemanticDegree old hold =
      minimumSemanticDegree (extendedSources old added) hnew := by
  apply Nat.le_antisymm
  · obtain ⟨C, hC, hdegree⟩ :=
      minimumSemanticDegree_spec (extendedSources old added) hnew
    have hrestricted := restrictSemanticCert_valid old added C hadded
      ⟨by simpa [semanticZero, zeroSubstitution, newZeroSubstitution,
        newExtendedZero] using hC.1,
       by simpa [semanticNative, nativeSubstitution, extendedSources,
        newNativeSubstitution, newExtendedNative] using hC.2⟩
    exact minimumSemanticDegree_le_of_bound old hold
      (minimumSemanticDegree (extendedSources old added) hnew)
      (restrictSemanticCert C) hrestricted
      (totalDegree_restrictSemanticCert_le C |>.trans hdegree)
  · obtain ⟨C, hC, hdegree⟩ := minimumSemanticDegree_spec old hold
    have hembed : semanticCert (extendedSources old added) (embedSemanticCert C) := by
      constructor
      · simpa [semanticZero, zeroSubstitution, newZeroSubstitution,
          newExtendedZero] using embedSemantic_zero C hC.1
      · simpa [semanticNative, nativeSubstitution, extendedSources,
          newNativeSubstitution, newExtendedNative] using
            embedSemantic_native old added C hC.2
    exact minimumSemanticDegree_le_of_bound (extendedSources old added)
      hnew (minimumSemanticDegree old hold) (embedSemanticCert C) hembed
      (totalDegree_embedSemanticCert_le C |>.trans hdegree)

theorem extendedSemanticCert_exists {I J : Type*}
    (old : I → Poly Old) (added : J → Poly (Sum Old Fresh))
    (hold : ∃ C : Poly (OldCertVar Old I), semanticCert old C) :
    ∃ C : Poly (NewCertVar Old Fresh I J),
      semanticCert (extendedSources old added) C := by
  obtain ⟨C, hC⟩ := hold
  refine ⟨embedSemanticCert C, ?_⟩
  constructor
  · simpa [semanticZero, zeroSubstitution, newZeroSubstitution,
      newExtendedZero] using embedSemantic_zero C hC.1
  · simpa [semanticNative, nativeSubstitution, extendedSources,
      newNativeSubstitution, newExtendedNative] using
        embedSemantic_native old added C hC.2

set_option maxHeartbeats 1000000 in
theorem minimum_semantic_degree_inert_extension_of_old {I J : Type*}
    (old : I → Poly Old) (added : J → Poly (Sum Old Fresh))
    (hadded : ∀ j, freshOne (added j) = 0)
    (hold : ∃ C : Poly (OldCertVar Old I), semanticCert old C) :
    minimumSemanticDegree old hold =
      minimumSemanticDegree (extendedSources old added)
        (extendedSemanticCert_exists old added hold) :=
  minimum_semantic_degree_inert_extension old added hadded hold
    (extendedSemanticCert_exists old added hold)

end
end InertIPS

theorem solution {Old Fresh I J : Type*}
    (old : I → InertIPS.Poly Old)
    (added : J → InertIPS.Poly (Sum Old Fresh))
    (hadded : ∀ j, InertIPS.freshOne (added j) = 0) :
    ((∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C) ↔
      ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I J)),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C) ∧
    ∀ (hold : ∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C)
      (hnew : ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I J)),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C),
      InertIPS.minimumSemanticDegree old hold =
        InertIPS.minimumSemanticDegree (InertIPS.extendedSources old added) hnew := by
  constructor
  · constructor
    · exact InertIPS.extendedSemanticCert_exists old added
    · rintro ⟨C, hC⟩
      refine ⟨InertIPS.restrictSemanticCert C, ?_⟩
      apply InertIPS.restrictSemanticCert_valid old added C hadded
      constructor
      · simpa [InertIPS.semanticZero, InertIPS.zeroSubstitution,
          InertIPS.newZeroSubstitution, InertIPS.newExtendedZero] using hC.1
      · simpa [InertIPS.semanticNative, InertIPS.nativeSubstitution,
          InertIPS.extendedSources, InertIPS.newNativeSubstitution,
          InertIPS.newExtendedNative] using hC.2
  · intro hold hnew
    exact InertIPS.minimum_semantic_degree_inert_extension old added hadded hold hnew

#print axioms solution
