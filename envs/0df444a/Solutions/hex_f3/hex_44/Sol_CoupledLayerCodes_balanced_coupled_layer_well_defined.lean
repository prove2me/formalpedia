-- Prove2me | solution 1 for CoupledLayerCodes.balanced_coupled_layer_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:23:04.04029+00:00
-- url     : https://prove2.me/submissions/f74da62f-ff5b-4f82-8f20-8f0acad272a0

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open CoupledLayerCodes

namespace P2M_f3449137

open Classical

/-! ### The single-qubit form -/

lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_add_right (a b c : Pauli1) : sym1 a (b + c) = sym1 a b + sym1 a c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma sym1_comm (a b : Pauli1) : sym1 a b = sym1 b a := by
  simp only [sym1]; ring

lemma sym1_smul_left (k : ZMod 2) (a b : Pauli1) : sym1 (k • a) b = k * sym1 a b := by
  simp only [sym1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-! ### Bilinearity and symmetry of `symp` -/

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  unfold symp
  simp [sym1_zero_right]

lemma symp_add_left {Ω : Type*} (P P' R : Pauli Ω) :
    symp (P + P') R = symp P R + symp P' R := by
  unfold symp
  rw [Finsupp.sum_add_index']
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_add_right {Ω : Type*} (P R R' : Pauli Ω) :
    symp P (R + R') = symp P R + symp P R' := by
  unfold symp
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro q _
  rw [Finsupp.add_apply, sym1_add_right]

lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (P : ι → Pauli Ω) (R : Pauli Ω) :
    symp (∑ i ∈ s, P i) R = ∑ i ∈ s, symp (P i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_left, ih]

lemma symp_sum_right {Ω ι : Type*} (s : Finset ι) (P : Pauli Ω) (R : ι → Pauli Ω) :
    symp P (∑ i ∈ s, R i) = ∑ i ∈ s, symp P (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_right, ih]

lemma symp_comm {Ω : Type*} (P R : Pauli Ω) : symp P R = symp R P := by
  classical
  unfold symp
  rw [Finsupp.sum_of_support_subset P (Finset.subset_union_left (s₂ := R.support)) _
      (by intro q _; exact sym1_zero_left _),
    Finsupp.sum_of_support_subset R (Finset.subset_union_right (s₁ := P.support)) _
      (by intro q _; exact sym1_zero_left _)]
  apply Finset.sum_congr rfl
  intro q _
  exact sym1_comm _ _

lemma symp_smul_left {Ω : Type*} (k : ZMod 2) (P R : Pauli Ω) :
    symp (k • P) R = k * symp P R := by
  unfold symp
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro q _
    exact sym1_smul_left _ _ _
  · intro q; exact sym1_zero_left _

lemma symp_smul_right {Ω : Type*} (k : ZMod 2) (P R : Pauli Ω) :
    symp P (k • R) = k * symp P R := by
  rw [symp_comm, symp_smul_left, symp_comm]

/-! ### Relabelling -/

lemma symp_relabel_left {X Y : Type*} (σ : X → Y) (P : Pauli X) (R : Pauli Y) :
    symp (relabel σ P) R = P.sum (fun x a => sym1 a (R (σ x))) := by
  unfold symp relabel
  rw [Finsupp.sum_mapDomain_index]
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_relabel_disj {X Y Z : Type*} (f : X → Z) (g : Y → Z) (h : ∀ x y, f x ≠ g y)
    (P : Pauli X) (R : Pauli Y) : symp (relabel f P) (relabel g R) = 0 := by
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  exact h x y hy.symm

lemma symp_relabel_inj {X Z : Type*} (f : X → Z) (hf : Function.Injective f)
    (P R : Pauli X) : symp (relabel f P) (relabel f R) = symp P R := by
  rw [symp_relabel_left]
  unfold symp relabel
  apply Finsupp.sum_congr
  intro x _
  rw [Finsupp.mapDomain_apply hf]

lemma relabel_zero {X Y : Type*} (σ : X → Y) : relabel σ (0 : Pauli X) = 0 := by
  unfold relabel; exact Finsupp.mapDomain_zero

lemma relabel_add {X Y : Type*} (σ : X → Y) (P P' : Pauli X) :
    relabel σ (P + P') = relabel σ P + relabel σ P' := by
  unfold relabel; exact Finsupp.mapDomain_add

lemma relabel_smul {X Y : Type*} (σ : X → Y) (c : ZMod 2) (P : Pauli X) :
    relabel σ (c • P) = c • relabel σ P := by
  unfold relabel; exact Finsupp.mapDomain_smul c P

lemma relabel_sum {X Y ι : Type*} (σ : X → Y) (s : Finset ι) (P : ι → Pauli X) :
    relabel σ (∑ i ∈ s, P i) = ∑ i ∈ s, relabel σ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relabel_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, relabel_add, ih]

/-! ### Overlaps over `𝔽₂` -/

lemma dot_eq_sum {Ω : Type*} (u v : Ω →₀ ZMod 2) : dot u v = v.sum (fun q c => c * u q) := by
  simp only [dot, dotL, Finsupp.linearCombination_apply, smul_eq_mul]

lemma dot_comm' {Ω : Type*} (u v : Ω →₀ ZMod 2) : dot u v = dot v u := by
  classical
  rw [dot_eq_sum, dot_eq_sum,
    Finsupp.sum_of_support_subset v (Finset.subset_union_right (s₁ := u.support)) _ (by simp),
    Finsupp.sum_of_support_subset u (Finset.subset_union_left (s₂ := v.support)) _ (by simp)]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma zmod2_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

/-! ### Pure types -/

lemma ofType_apply {Ω : Type*} (τ : PauliType) (v : Ω →₀ ZMod 2) (q : Ω) :
    ofType τ v q = v q • τ.vec := by
  simp [ofType]

lemma Xop_apply {Ω : Type*} (v : Ω →₀ ZMod 2) (q : Ω) : Xop v q = (v q, 0) := by
  simp [Xop, ofType, PauliType.vec]

lemma Zop_apply {Ω : Type*} (v : Ω →₀ ZMod 2) (q : Ω) : Zop v q = (0, v q) := by
  simp [Zop, ofType, PauliType.vec]

lemma symp_ofType {Ω : Type*} (τ : PauliType) (u : Ω →₀ ZMod 2) (R : Pauli Ω) :
    symp (ofType τ u) R = u.sum (fun q c => sym1 (c • τ.vec) (R q)) := by
  unfold symp ofType
  rw [Finsupp.sum_mapRange_index]
  intro q
  simp [sym1]

lemma symp_X_Z {Ω : Type*} (u v : Ω →₀ ZMod 2) : symp (Xop u) (Zop v) = dot u v := by
  unfold Xop
  rw [symp_ofType, dot_comm', dot_eq_sum]
  apply Finsupp.sum_congr
  intro q _
  simp [sym1, Zop_apply, PauliType.vec]

lemma symp_Z_X {Ω : Type*} (u v : Ω →₀ ZMod 2) : symp (Zop u) (Xop v) = dot u v := by
  unfold Zop
  rw [symp_ofType, dot_comm', dot_eq_sum]
  apply Finsupp.sum_congr
  intro q _
  simp [sym1, Xop_apply, PauliType.vec]

lemma symp_pureX {Ω : Type*} {P R : Pauli Ω} (hP : IsPureType .X P) (hR : IsPureType .X R) :
    symp P R = 0 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  simp [sym1, ofType_apply, PauliType.vec]

lemma symp_pureZ {Ω : Type*} {P R : Pauli Ω} (hP : IsPureType .Z P) (hR : IsPureType .Z R) :
    symp P R = 0 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  simp [sym1, ofType_apply, PauliType.vec]

lemma ofType_zero {Ω : Type*} (τ : PauliType) : ofType τ (0 : Ω →₀ ZMod 2) = 0 := by
  unfold ofType; simp

lemma ofType_add' {Ω : Type*} (τ : PauliType) (u v : Ω →₀ ZMod 2) :
    ofType τ (u + v) = ofType τ u + ofType τ v := by
  unfold ofType
  exact Finsupp.mapRange_add (fun x y => add_smul x y τ.vec) u v

lemma ofType_smul {Ω : Type*} (τ : PauliType) (c : ZMod 2) (u : Ω →₀ ZMod 2) :
    ofType τ (c • u) = c • ofType τ u := by
  apply Finsupp.ext
  intro q
  rw [Finsupp.smul_apply, ofType_apply, ofType_apply, Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma relabel_ofType {X Y : Type*} (σ : X → Y) (τ : PauliType) (v : X →₀ ZMod 2) :
    relabel σ (ofType τ v) = ofType τ (Finsupp.mapDomain σ v) := by
  unfold relabel ofType
  exact Finsupp.mapDomain_mapRange σ v _ _ (fun x y => add_smul x y τ.vec)

lemma isPure_add {Ω : Type*} {τ : PauliType} {P R : Pauli Ω} (hP : IsPureType τ P)
    (hR : IsPureType τ R) : IsPureType τ (P + R) := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  exact ⟨u + v, (ofType_add' τ u v).symm⟩

lemma isPure_zero {Ω : Type*} (τ : PauliType) : IsPureType τ (0 : Pauli Ω) :=
  ⟨0, (ofType_zero τ).symm⟩

lemma isPure_smul {Ω : Type*} {τ : PauliType} (c : ZMod 2) {P : Pauli Ω}
    (hP : IsPureType τ P) : IsPureType τ (c • P) := by
  obtain ⟨u, rfl⟩ := hP
  exact ⟨c • u, (ofType_smul τ c u).symm⟩

lemma isPure_sum {Ω ι : Type*} {τ : PauliType} (s : Finset ι) (P : ι → Pauli Ω)
    (h : ∀ i ∈ s, IsPureType τ (P i)) : IsPureType τ (∑ i ∈ s, P i) :=
  Finset.sum_induction P (IsPureType τ) (fun _ _ ha hb => isPure_add ha hb) (isPure_zero τ) h

lemma isPure_relabel {X Y : Type*} {τ : PauliType} (σ : X → Y) {P : Pauli X}
    (hP : IsPureType τ P) : IsPureType τ (relabel σ P) := by
  obtain ⟨v, rfl⟩ := hP
  exact ⟨_, relabel_ofType σ τ v⟩

lemma isPure_span {Ω : Type*} {τ : PauliType} (S : Set (Pauli Ω))
    (hS : ∀ P ∈ S, IsPureType τ P) {x : Pauli Ω} (hx : x ∈ Submodule.span (ZMod 2) S) :
    IsPureType τ x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact isPure_zero τ
  | add x y _ _ hx hy => exact isPure_add hx hy
  | smul k x _ hx => exact isPure_smul k hx

/-! ### Layers -/

lemma layerAt_apply {Q1 Q2 : Type*} (q2 : Q2) (P : Pauli Q1) (q1 : Q1) (q2' : Q2) :
    layerAt q2 P (q1, q2') = if q2 = q2' then P q1 else 0 := by
  unfold layerAt relabel
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun x y hxy => by simpa using hxy) P q1
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, hy⟩
    exact h (by simp at hy; exact hy.2)

lemma symp_layerAt_layerAt {Q1 Q2 : Type*} (q2 q2' : Q2) (P R : Pauli Q1) :
    symp (layerAt q2 P) (layerAt q2' R) = if q2 = q2' then symp P R else 0 := by
  unfold layerAt
  split_ifs with h
  · subst h
    exact symp_relabel_inj _ (fun x y hxy => by simpa using hxy) _ _
  · exact symp_relabel_disj _ _ (fun x y hxy => h (by simp at hxy; exact hxy.2)) _ _

lemma symp_layerAt_right {Q1 Q2 : Type*} (P : Pauli (Q1 × Q2)) (q2 : Q2) (R : Pauli Q1) :
    symp P (layerAt q2 R) = R.sum (fun q1 a => sym1 (P (q1, q2)) a) := by
  rw [symp_comm]
  unfold layerAt
  rw [symp_relabel_left]
  apply Finsupp.sum_congr
  intro x _
  exact sym1_comm _ _

lemma isPure_layerAt {Q1 Q2 : Type*} {τ : PauliType} (q2 : Q2) {P : Pauli Q1}
    (hP : IsPureType τ P) : IsPureType τ (layerAt q2 P) := isPure_relabel _ hP



lemma sym1_smul_right (k : ZMod 2) (a b : Pauli1) : sym1 a (k • b) = k * sym1 a b := by
  simp only [sym1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sym1_self (τ : PauliType) : sym1 τ.vec τ.vec = 0 := by
  cases τ <;> decide

lemma support_ofType {Ω : Type*} (τ : PauliType) (v : Ω →₀ ZMod 2) :
    (ofType τ v).support = v.support := by
  ext q
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ofType_apply]
  constructor
  · intro h h0
    apply h
    rw [h0, zero_smul]
  · intro h h0
    have h1 := zmod2_ne_zero h
    rw [h1, one_smul] at h0
    cases τ <;> simp [PauliType.vec] at h0

lemma symp_pure_same {Ω : Type*} {τ : PauliType} {P R : Pauli Ω} (hP : IsPureType τ P)
    (hR : IsPureType τ R) : symp P R = 0 := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hR
  rw [symp_ofType]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro q _
  beta_reduce
  rw [ofType_apply, sym1_smul_left, sym1_smul_right, sym1_self, mul_zero, mul_zero]

/-- The symplectic form of two operators that are pointwise multiples of fixed single-qubit
Paulis. -/
lemma symp_of_pointwise {Ω : Type*} (P R : Pauli Ω) (a b : Ω → ZMod 2) (σ σ' : Pauli1)
    (hP : ∀ x, P x = a x • σ) (hR : ∀ x, R x = b x • σ') :
    symp P R = (∑ x ∈ P.support, a x * b x) * sym1 σ σ' := by
  unfold symp Finsupp.sum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  beta_reduce
  rw [hP, hR, sym1_smul_left, sym1_smul_right]
  ring

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-! ### Single-qubit Cliffords -/

lemma det_aux : ∀ p q r t : ZMod 2, ((p, q) : Pauli1) ≠ 0 → ((r, t) : Pauli1) ≠ 0 →
    ((p, q) : Pauli1) ≠ (r, t) → p * t + q * r = 1 := by decide

/-- Every single-qubit Clifford (an invertible linear map of `𝔽₂²`) preserves `sym1`. -/
lemma sym1_map (u : Cliff1) (a b : Pauli1) : sym1 (u a) (u b) = sym1 a b := by
  have e1 : ((1, 0) : Pauli1) ≠ 0 := by decide
  have e2 : ((0, 1) : Pauli1) ≠ 0 := by decide
  have e12 : ((1, 0) : Pauli1) ≠ (0, 1) := by decide
  have h1 : u (1, 0) ≠ 0 := fun h => e1 (u.map_eq_zero_iff.mp h)
  have h2 : u (0, 1) ≠ 0 := fun h => e2 (u.map_eq_zero_iff.mp h)
  have h12 : u (1, 0) ≠ u (0, 1) := fun h => e12 (u.injective h)
  have hdec : ∀ x : Pauli1, x = x.1 • ((1, 0) : Pauli1) + x.2 • ((0, 1) : Pauli1) := by
    intro x; ext <;> simp
  have hdet := det_aux (u (1, 0)).1 (u (1, 0)).2 (u (0, 1)).1 (u (0, 1)).2 h1 h2 h12
  have h2' : (2 : ZMod 2) = 0 := rfl
  conv_lhs => rw [hdec a, hdec b, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [sym1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (a.1 * b.1 * (u (1, 0)).1 * (u (1, 0)).2 +
    a.2 * b.2 * (u (0, 1)).1 * (u (0, 1)).2) * h2' + (a.1 * b.2 + a.2 * b.1) * hdet

lemma symp_mapRange (u : Cliff1) {Ω : Type*} (P R : Pauli Ω) :
    symp (Finsupp.mapRange u u.map_zero P) (Finsupp.mapRange u u.map_zero R) = symp P R := by
  unfold symp
  rw [Finsupp.sum_mapRange_index]
  · apply Finsupp.sum_congr
    intro x _
    rw [Finsupp.mapRange_apply, sym1_map]
  · intro _; exact sym1_zero_left _

lemma cliff_one {G : Type*} [Group G] (c : G → Cliff1) (hc : IsCliffRep c) (x : Pauli1) :
    c 1 x = x := by
  have h := hc 1 1
  rw [mul_one] at h
  have h2 : c 1 (c 1 x) = c 1 x := by
    conv_rhs => rw [h]
    rfl
  exact (c 1).injective h2

lemma cliff_inv_symm {G : Type*} [Group G] (c : G → Cliff1) (hc : IsCliffRep c) (g : G)
    (x : Pauli1) : (c g⁻¹).symm x = c g x := by
  have h := hc g g⁻¹
  rw [mul_inv_cancel] at h
  have h2 : c g⁻¹ (c g x) = x := by
    have := congrArg (fun u : Cliff1 => u x) h
    simp only [LinearEquiv.trans_apply] at this
    rw [← this, cliff_one c hc]
  rw [LinearEquiv.symm_apply_eq]
  exact h2.symm

/-! ### Group actions -/

lemma act_inj {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act) (g : G) :
    Function.Injective (fun x => act x g) := by
  intro a b hab
  have h1 : act (act a g) g⁻¹ = act (act b g) g⁻¹ := by
    simp only at hab
    rw [hab]
  rwa [hact.2, hact.2, mul_inv_cancel, hact.1, hact.1] at h1

lemma actL_inj {G X : Type*} [Group G] (act : G → X → X) (hact : IsLeftAction act) (g : G) :
    Function.Injective (act g) := by
  intro a b hab
  have h1 : act g⁻¹ (act g a) = act g⁻¹ (act g b) := by rw [hab]
  rwa [hact.2, hact.2, inv_mul_cancel, hact.1, hact.1] at h1

lemma free_left_cancel {G X : Type*} [Group G] (act : G → X → X) (hact : IsLeftAction act)
    (hfree : IsFreeLeft act) (x : X) (g h : G) (e : act g x = act h x) : g = h := by
  have h1 : act h⁻¹ (act g x) = act h⁻¹ (act h x) := by rw [e]
  rw [hact.2, hact.2, inv_mul_cancel, hact.1] at h1
  have := hfree _ x h1
  exact (inv_mul_eq_one.mp this).symm

lemma rep_rep {G X : Type*} [Group G] (act : G → X → X) (rep : X → X) (elt : X → G)
    (hsec : IsLeftSection act rep elt) (x : X) : rep (rep x) = rep x := by
  have h := hsec.2 (elt x) (rep x)
  rw [hsec.1 x] at h
  exact h.symm

lemma elt_act_left {G X : Type*} [Group G] (act : G → X → X) (rep : X → X) (elt : X → G)
    (hact : IsLeftAction act) (hfree : IsFreeLeft act) (hsec : IsLeftSection act rep elt)
    (g : G) (x : X) : elt (act g x) = g * elt x := by
  apply free_left_cancel act hact hfree (rep x)
  have h1 := hsec.1 (act g x)
  rw [hsec.2 g x] at h1
  rw [h1, ← hact.2, hsec.1 x]

lemma elt_of_rep {G X : Type*} [Group G] (act : G → X → X) (rep : X → X) (elt : X → G)
    (hfree : IsFreeLeft act) (hsec : IsLeftSection act rep elt) (x : X) (hx : rep x = x) :
    elt x = 1 := by
  apply hfree (elt x) x
  have h := hsec.1 x
  rw [hx] at h
  exact h

lemma actR_apply {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (h : G) (P : Pauli X) (x : X) :
    actR act c h P x = c h (P (act x h⁻¹)) := by
  have hx : act (act x h⁻¹) h = x := by rw [hact.2, inv_mul_cancel, hact.1]
  unfold actR permute
  have := Finsupp.mapDomain_apply (act_inj act hact h)
    (Finsupp.mapRange (c h) (c h).map_zero P) (act x h⁻¹)
  simp only [hx] at this
  rw [this, Finsupp.mapRange_apply]

lemma actL_apply {G X : Type*} [Group G] (act : G → X → X) (hact : IsLeftAction act)
    (c : G → Cliff1) (g : G) (P : Pauli X) (x : X) :
    actL act c g P x = (c g).symm (P (act g⁻¹ x)) := by
  have hx : act g (act g⁻¹ x) = x := by rw [hact.2, mul_inv_cancel, hact.1]
  unfold actL permute
  have := Finsupp.mapDomain_apply (actL_inj act hact g)
    (Finsupp.mapRange (c g).symm (c g).symm.map_zero P) (act g⁻¹ x)
  rw [hx] at this
  rw [this, Finsupp.mapRange_apply]

lemma support_actL {G X : Type*} [Group G] (act : G → X → X) (hact : IsLeftAction act)
    (c : G → Cliff1) (g : G) (P : Pauli X) :
    (actL act c g P).support = P.support.image (act g) := by
  unfold actL permute
  rw [Finsupp.mapDomain_support_of_injective (actL_inj act hact g),
    Finsupp.support_mapRange_of_injective _ _ (c g).symm.injective]

lemma actR_comp {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (hc : IsCliffRep c) (g h : G) (P : Pauli X) :
    actR act c h (actR act c g P) = actR act c (g * h) P := by
  apply Finsupp.ext
  intro x
  rw [actR_apply act hact, actR_apply act hact, actR_apply act hact, hc, hact.2, mul_inv_rev]
  rfl

lemma actR_one {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (hc : IsCliffRep c) (P : Pauli X) : actR act c 1 P = P := by
  apply Finsupp.ext
  intro x
  rw [actR_apply act hact, inv_one, hact.1, cliff_one c hc]

lemma symp_actR {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (g : G) (P R : Pauli X) :
    symp (actR act c g P) (actR act c g R) = symp P R := by
  have e : ∀ Q : Pauli X, actR act c g Q =
      relabel (fun x => act x g) (Finsupp.mapRange (c g) (c g).map_zero Q) := fun Q => rfl
  rw [e, e, symp_relabel_inj _ (act_inj act hact g), symp_mapRange]

lemma symp_actR_actR {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (hc : IsCliffRep c) (a b : G) (P R : Pauli X) :
    symp (actR act c a P) (actR act c b R) = symp (actR act c (a * b⁻¹) P) R := by
  rw [← symp_actR act hact c b⁻¹ (actR act c a P), actR_comp act hact c hc,
    actR_comp act hact c hc, mul_inv_cancel, actR_one act hact c hc]

lemma symp_actR_right {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (hc : IsCliffRep c) (g : G) (P R : Pauli X) :
    symp P (actR act c g R) = symp (actR act c g⁻¹ P) R := by
  conv_lhs => rw [← actR_one act hact c hc P]
  rw [symp_actR_actR act hact c hc, one_mul]


/-! ### The layer terms -/

section Layer

variable {G : Type} [Group G] {Q1 Q2 : Type}

omit [Group G] in
lemma termE_eq (act1 : Q1 → G → Q1) (c : G → Cliff1) (rep2 : Q2 → Q2) (elt2 : Q2 → G)
    (e : Pauli Q1) (q2 : Q2) :
    termE act1 c rep2 elt2 e q2 = layerAt (rep2 q2) (actR act1 c (elt2 q2) e) := rfl

lemma actR_ofType_apply (act1 : Q1 → G → Q1) (hact1 : IsRightAction act1) (c : G → Cliff1)
    (g : G) (τ : PauliType) (v : Q1 →₀ ZMod 2) (x : Q1) :
    actR act1 c g (ofType τ v) x = v (act1 x g⁻¹) • c g τ.vec := by
  rw [actR_apply act1 hact1, ofType_apply, map_smul]

lemma actL_ofType_apply (act2 : G → Q2 → Q2) (hact2 : IsLeftAction act2) (c : G → Cliff1)
    (hc : IsCliffRep c) (g : G) (τ : PauliType) (w : Q2 →₀ ZMod 2) (x : Q2) :
    actL act2 c g⁻¹ (ofType τ w) x = w (act2 g x) • c g τ.vec := by
  rw [actL_apply act2 hact2, inv_inv, ofType_apply, map_smul, cliff_inv_symm c hc]

/-- **Commutation of the layer parts** of two code-switching terms: the layer parts of
`A(e, f̃)` and `A(e', f̃')` commute whenever every translate of `f̃` commutes with `f̃'`. -/
lemma layer_comm (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G)
    (hact1 : IsRightAction act1) (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2)
    (hc : IsCliffRep c) (hsec : IsLeftSection act2 rep2 elt2)
    (τ τ' : PauliType) (v v' : Q1 →₀ ZMod 2) (w w' : Q2 →₀ ZMod 2)
    (hFF : ∀ g : G, symp (ofType τ' w') (actL act2 c g⁻¹ (ofType τ w)) = 0) :
    symp (layerA act1 c rep2 elt2 (ofType τ v) (ofType τ w))
      (layerA act1 c rep2 elt2 (ofType τ' v') (ofType τ' w')) = 0 := by
  set Ψ : G → ZMod 2 := fun g => symp (actR act1 c g (ofType τ v)) (ofType τ' v') with hΨ
  set Hs : Finset G := (w.support ×ˢ w'.support).image (fun p => elt2 p.1 * (elt2 p.2)⁻¹)
    with hHs
  have step1 : symp (layerA act1 c rep2 elt2 (ofType τ v) (ofType τ w))
      (layerA act1 c rep2 elt2 (ofType τ' v') (ofType τ' w')) =
      ∑ q2' ∈ w'.support, ∑ q2 ∈ w.support,
        (if rep2 q2 = rep2 q2' then Ψ (elt2 q2 * (elt2 q2')⁻¹) else 0) := by
    unfold layerA
    rw [support_ofType, support_ofType, symp_sum_left]
    simp_rw [symp_sum_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q2' _
    apply Finset.sum_congr rfl
    intro q2 _
    rw [termE_eq, termE_eq, symp_layerAt_layerAt]
    split_ifs
    · rw [symp_actR_actR act1 hact1 c hc]
    · rfl
  have step2 : ∀ q2' ∈ w'.support, ∑ q2 ∈ w.support,
      (if rep2 q2 = rep2 q2' then Ψ (elt2 q2 * (elt2 q2')⁻¹) else 0) =
      ∑ g ∈ Hs, w (act2 g q2') * Ψ g := by
    intro q2' hq2'
    rw [← Finset.sum_filter]
    apply Finset.sum_of_injOn (fun q2 => elt2 q2 * (elt2 q2')⁻¹)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have he : elt2 a = elt2 b := mul_right_cancel hab
      rw [← hsec.1 a, ← hsec.1 b, ha.2, hb.2, he]
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, hHs, Finset.mem_image]
      exact ⟨(a, q2'), Finset.mem_product.mpr ⟨ha.1, hq2'⟩, rfl⟩
    · intro g _ hg
      by_contra hne
      apply hg
      have hw : w (act2 g q2') ≠ 0 := by
        intro h0
        apply hne
        rw [h0, zero_mul]
      refine ⟨act2 g q2', ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finsupp.mem_support_iff.mpr hw, hsec.2 g q2'⟩
      · simp only
        rw [elt_act_left act2 rep2 elt2 hact2 hfree2 hsec, mul_inv_cancel_right]
    · intro a ha
      rw [Finset.mem_filter] at ha
      have hpos : act2 (elt2 a * (elt2 q2')⁻¹) q2' = a := by
        have h1 : act2 (elt2 a * (elt2 q2')⁻¹) q2' =
            act2 (elt2 a * (elt2 q2')⁻¹) (act2 (elt2 q2') (rep2 q2')) := by rw [hsec.1 q2']
        rw [h1, hact2.2, inv_mul_cancel_right, ← ha.2, hsec.1]
      rw [hpos, zmod2_ne_zero (Finsupp.mem_support_iff.mp ha.1), one_mul]
  rw [step1, Finset.sum_congr rfl step2, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro g _
  rw [← Finset.sum_mul]
  have hK : (∑ q2' ∈ w'.support, w (act2 g q2')) * sym1 τ'.vec (c g τ.vec) = 0 := by
    have h := hFF g
    rw [symp_of_pointwise _ _ (fun x => w' x) (fun x => w (act2 g x)) τ'.vec (c g τ.vec)
      (ofType_apply τ' w') (actL_ofType_apply act2 hact2 c hc g τ w), support_ofType] at h
    rw [← h]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [zmod2_ne_zero (Finsupp.mem_support_iff.mp hx), one_mul]
  have hΨg : Ψ g = (∑ x ∈ (actR act1 c g (ofType τ v)).support, v (act1 x g⁻¹) * v' x) *
      sym1 (c g τ.vec) τ'.vec :=
    symp_of_pointwise _ _ _ _ _ _ (actR_ofType_apply act1 hact1 c g τ v) (ofType_apply τ' v')
  rw [hΨg, sym1_comm (c g τ.vec), mul_left_comm, hK, mul_zero]

end Layer

/-! ### Balanced coupled-layer data -/

section BCL

variable {G : Type} [Group G] {Q1 Q2 T S : Type} (D : BCLData G Q1 Q2 T S)

lemma aux_aux_same (s : S) (P P' : Pauli (D.Qa s)) :
    symp (D.aux s P) (D.aux s P') = symp P P' := by
  unfold BCLData.aux
  rw [symp_relabel_left]
  unfold symp relabel
  apply Finsupp.sum_congr
  intro x _
  rw [Finsupp.mapDomain_apply]
  intro y z hyz
  simpa using hyz

lemma aux_aux_ne {s s' : S} (h : s ≠ s') (P : Pauli (D.Qa s)) (P' : Pauli (D.Qa s')) :
    symp (D.aux s P) (D.aux s' P') = 0 := by
  unfold BCLData.aux
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at hy
  exact h hy.1.symm

lemma aux_layerEmb (s : S) (P : Pauli (D.Qa s)) (P' : Pauli (Q1 × Q2)) :
    symp (D.aux s P) (D.layerEmb P') = 0 := by
  unfold BCLData.aux
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold BCLData.layerEmb relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  simp at hy

lemma layerEmb_aux (s : S) (P' : Pauli (Q1 × Q2)) (P : Pauli (D.Qa s)) :
    symp (D.layerEmb P') (D.aux s P) = 0 := by
  rw [symp_comm]
  exact aux_layerEmb D s P P'

lemma layerEmb_layerEmb (P P' : Pauli (Q1 × Q2)) :
    symp (D.layerEmb P) (D.layerEmb P') = symp P P' := by
  unfold BCLData.layerEmb
  exact symp_relabel_inj _ Sum.inl_injective _ _


lemma bcl_AA (hD : D.IsValid) (s s' : S) (i : D.E s) (i' : D.E s') (hs : D.repS s = s)
    (hs' : D.repS s' = s') : symp (D.A s i) (D.A s' i') = 0 := by
  obtain ⟨hact1, hact2, hactT, hactS, hc, hfree1, hfree2, hfreeS, hhcomm, hfcomm, hhact, hfact,
    hfpure, hsec2, hsecS, hnbr, hrep⟩ := hD
  have hlayer : symp (layerA D.act1 D.c D.rep2 D.elt2 (D.e s i) (D.f s))
      (layerA D.act1 D.c D.rep2 D.elt2 (D.e s' i') (D.f s')) = 0 := by
    obtain ⟨v, hv⟩ := (hrep s hs).1 i
    obtain ⟨v', hv'⟩ := (hrep s' hs').1 i'
    obtain ⟨w, hw⟩ := hfpure s
    obtain ⟨w', hw'⟩ := hfpure s'
    rw [hv, hv', hw, hw']
    apply layer_comm D.act1 D.act2 D.c D.rep2 D.elt2 hact1 hact2 hfree2 hc hsec2
    intro g
    rw [← hw, ← hw', ← hfact]
    exact hfcomm _ _
  have haux : symp (D.aux s (D.Γ s (Sum.inr i))) (D.aux s' (D.Γ s' (Sum.inr i'))) = 0 := by
    by_cases hss : s = s'
    · subst hss
      rw [aux_aux_same, (hrep s hs).2.2 (Sum.inr i) (Sum.inr i')]
      simp only [Sum.elim_inr]
      exact symp_pure_same ((hrep s hs).1 i) ((hrep s hs).1 i')
    · exact aux_aux_ne D hss _ _
  unfold BCLData.A
  simp only [symp_add_left, symp_add_right, aux_layerEmb, layerEmb_aux, layerEmb_layerEmb,
    haux, hlayer, add_zero]

lemma bcl_auxinl (hD : D.IsValid) (r r' : S) (hr : D.repS r = r) (hr' : D.repS r' = r')
    (a a' : T) : symp (D.aux r (D.Γ r (Sum.inl a))) (D.aux r' (D.Γ r' (Sum.inl a'))) = 0 := by
  by_cases h : r = r'
  · subst h
    rw [aux_aux_same, (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r hr).2.2 (Sum.inl a) (Sum.inl a')]
    simp only [Sum.elim_inl]
    exact hD.2.2.2.2.2.2.2.2.1 a a'
  · exact aux_aux_ne D h _ _

lemma bcl_AB_bij (hD : D.IsValid) (s : S) (i : D.E s) (t : T) (q : Q2) (hs : D.repS s = s)
    (hq : D.rep2 q = q) :
    ∑ s' ∈ (D.nbr q).filter (fun s' => D.repS s' = s),
        symp (actR D.act1 D.c (D.eltS s')⁻¹ (D.e s i)) (D.h t) =
      ∑ q2 ∈ (D.f s).support.filter (fun q2 => D.rep2 q2 = q),
        symp (actR D.act1 D.c (D.elt2 q2) (D.e s i)) (D.h t) := by
  obtain ⟨hact1, hact2, hactT, hactS, hc, hfree1, hfree2, hfreeS, hhcomm, hfcomm, hhact, hfact,
    hfpure, hsec2, hsecS, hnbr, hrep⟩ := hD
  apply Finset.sum_nbij' (fun s' => D.act2 (D.eltS s')⁻¹ q)
    (fun q2 => D.actS (D.elt2 q2)⁻¹ s)
  · intro s' hs'
    rw [Finset.mem_filter] at hs' ⊢
    obtain ⟨hn, hr⟩ := hs'
    refine ⟨?_, ?_⟩
    · rw [hnbr] at hn
      have hs'eq : D.actS (D.eltS s') s = s' := by
        rw [← hr]
        exact hsecS.1 s'
      rw [← hs'eq, hfact, support_actL D.act2 hact2] at hn
      obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hn
      rw [← hyq, hact2.2, inv_mul_cancel, hact2.1]
      exact hy
    · rw [hsec2.2, hq]
  · intro q2 hq2
    rw [Finset.mem_filter] at hq2 ⊢
    obtain ⟨hsupp, hr⟩ := hq2
    refine ⟨?_, ?_⟩
    · rw [hnbr, hfact, support_actL D.act2 hact2]
      apply Finset.mem_image.mpr
      refine ⟨q2, hsupp, ?_⟩
      have h1 : D.act2 (D.elt2 q2)⁻¹ q2 =
          D.act2 (D.elt2 q2)⁻¹ (D.act2 (D.elt2 q2) (D.rep2 q2)) := by rw [hsec2.1 q2]
      rw [h1, hact2.2, inv_mul_cancel, hact2.1, hr]
    · rw [hsecS.2, hs]
  · intro s' hs'
    rw [Finset.mem_filter] at hs'
    rw [elt_act_left D.act2 D.rep2 D.elt2 hact2 hfree2 hsec2,
      elt_of_rep D.act2 D.rep2 D.elt2 hfree2 hsec2 q hq, mul_one, inv_inv]
    have h1 : D.actS (D.eltS s') s = D.actS (D.eltS s') (D.repS s') := by rw [hs'.2]
    rw [h1, hsecS.1]
  · intro q2 hq2
    rw [Finset.mem_filter] at hq2
    rw [elt_act_left D.actS D.repS D.eltS hactS hfreeS hsecS,
      elt_of_rep D.actS D.repS D.eltS hfreeS hsecS s hs, mul_one, inv_inv]
    have h1 : D.act2 (D.elt2 q2) q = D.act2 (D.elt2 q2) (D.rep2 q2) := by rw [hq2.2]
    rw [h1, hsec2.1]
  · intro s' _
    rw [elt_act_left D.act2 D.rep2 D.elt2 hact2 hfree2 hsec2,
      elt_of_rep D.act2 D.rep2 D.elt2 hfree2 hsec2 q hq, mul_one]

lemma bcl_AB (hD : D.IsValid) (s : S) (i : D.E s) (t : T) (q : Q2) (hs : D.repS s = s)
    (hq : D.rep2 q = q) : symp (D.A s i) (D.B t q) = 0 := by
  have hbij := bcl_AB_bij D hD s i t q hs hq
  obtain ⟨hact1, hact2, hactT, hactS, hc, hfree1, hfree2, hfreeS, hhcomm, hfcomm, hhact, hfact,
    hfpure, hsec2, hsecS, hnbr, hrep⟩ := hD
  have hCP := (hrep s hs).2.2
  have hX1 : ∀ s' ∈ D.nbr q, symp (D.aux s (D.Γ s (Sum.inr i)))
      (D.aux (D.repS s') (D.Γ (D.repS s') (Sum.inl (D.actT t (D.eltS s'))))) =
      if D.repS s' = s then symp (actR D.act1 D.c (D.eltS s')⁻¹ (D.e s i)) (D.h t)
      else 0 := by
    intro s' _
    by_cases hs' : D.repS s' = s
    · rw [if_pos hs']
      rw [hs']
      rw [aux_aux_same, hCP (Sum.inr i) (Sum.inl _)]
      simp only [Sum.elim_inr, Sum.elim_inl]
      rw [hhact, symp_actR_right D.act1 hact1 D.c hc]
    · rw [if_neg hs']
      exact aux_aux_ne D (fun h => hs' h.symm) _ _
  have hX2 : symp (layerA D.act1 D.c D.rep2 D.elt2 (D.e s i) (D.f s)) (layerAt q (D.h t)) =
      ∑ q2 ∈ (D.f s).support, if D.rep2 q2 = q then
        symp (actR D.act1 D.c (D.elt2 q2) (D.e s i)) (D.h t) else 0 := by
    unfold layerA
    rw [symp_sum_left]
    apply Finset.sum_congr rfl
    intro q2 _
    rw [termE_eq, symp_layerAt_layerAt]
  unfold BCLData.A BCLData.B
  simp only [symp_add_left, symp_add_right, symp_sum_right, aux_layerEmb, layerEmb_aux,
    layerEmb_layerEmb, add_zero, zero_add]
  rw [Finset.sum_congr rfl hX1, hX2, ← Finset.sum_filter, ← Finset.sum_filter, hbij]
  exact zmod2_add_self _

lemma bcl_BB (hD : D.IsValid) (t t' : T) (q q' : Q2) :
    symp (D.B t q) (D.B t' q') = 0 := by
  unfold BCLData.B
  simp only [symp_add_left, symp_add_right, symp_sum_left, symp_sum_right, aux_layerEmb,
    layerEmb_aux, layerEmb_layerEmb, Finset.sum_const_zero, add_zero, zero_add]
  have hh : symp (D.h t) (D.h t') = 0 := hD.2.2.2.2.2.2.2.2.1 t t'
  have hsecS : IsLeftSection D.actS D.repS D.eltS := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [symp_layerAt_layerAt, hh, ite_self, zero_add]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  apply bcl_auxinl D hD
  · exact rep_rep _ _ _ hsecS y
  · exact rep_rep _ _ _ hsecS x

lemma bcl_BS0 (hD : D.IsValid) (t : T) (q : Q2) (hq : D.rep2 q = q) : D.B t q ∈ D.S0 := by
  unfold BCLData.B
  refine Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨t, q, hq, rfl⟩))
    (Submodule.sum_mem _ (fun s _ => Submodule.subset_span
      (Or.inr ⟨D.repS s, _, rep_rep D.actS D.repS D.eltS
        hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s, rfl⟩)))

end BCL

end P2M_f3449137

open P2M_f3449137

theorem solution {G Q1 Q2 T S : Type} [Group G]
    (D : BCLData G Q1 Q2 T S) (hD : D.IsValid) :
    (∀ (s s' : S) (i : D.E s) (i' : D.E s'), D.repS s = s → D.repS s' = s' →
      symp (D.A s i) (D.A s' i') = 0) ∧
    (∀ (s : S) (i : D.E s) (t : T) (q : Q2), D.repS s = s → D.rep2 q = q →
      symp (D.A s i) (D.B t q) = 0) ∧
    (∀ (t t' : T) (q q' : Q2), D.rep2 q = q → D.rep2 q' = q' →
      symp (D.B t q) (D.B t' q') = 0) ∧
    (∀ (t : T) (q : Q2), D.rep2 q = q → D.B t q ∈ D.S0) ∧
    D.group ≤ D.switched := by
  refine ⟨fun s s' i i' hs hs' => bcl_AA D hD s s' i i' hs hs',
    fun s i t q hs hq => bcl_AB D hD s i t q hs hq,
    fun t t' q q' _ _ => bcl_BB D hD t t' q q',
    fun t q hq => bcl_BS0 D hD t q hq, ?_⟩
  unfold BCLData.group BCLData.switched codeSwitch
  rw [Submodule.span_le]
  rintro P (hP | ⟨t, q, hq, rfl⟩)
  · exact Submodule.subset_span (Or.inl hP)
  · apply Submodule.subset_span
    refine Or.inr ⟨bcl_BS0 D hD t q hq, ?_⟩
    rintro m ⟨s, i, hs, rfl⟩
    rw [symp_comm]
    exact bcl_AB D hD s i t q hs hq
