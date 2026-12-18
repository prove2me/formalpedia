-- Prove2me | solution 1 for CoupledLayerCodes.xyz_coupled_layer
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:37:38.788599+00:00
-- url     : https://prove2.me/submissions/9c6346f9-a37a-4aed-bdaf-62621eaadf4c

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

open Classical
open CoupledLayerCodes

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sym1_comm (a b : Pauli1) : sym1 a b = sym1 b a := by
  simp only [sym1]; ring

private lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

private lemma sym1_smul_left (k : ZMod 2) (a b : Pauli1) : sym1 (k • a) b = k * sym1 a b := by
  simp only [sym1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma symp_comm {Ω : Type*} (P Q : Pauli Ω) : symp P Q = symp Q P := by
  simp only [symp, Finsupp.sum]
  have h1 : ∑ x ∈ P.support, sym1 (P x) (Q x) = ∑ x ∈ P.support ∪ Q.support, sym1 (P x) (Q x) := by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Q.support))]
    intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx, sym1]
  have h2 : ∑ x ∈ Q.support, sym1 (Q x) (P x) = ∑ x ∈ P.support ∪ Q.support, sym1 (Q x) (P x) := by
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := P.support))]
    intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx, sym1]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun x _ => sym1_comm (P x) (Q x)

private lemma symp_add_left {Ω : Type*} (P₁ P₂ Q : Pauli Ω) :
    symp (P₁ + P₂) Q = symp P₁ Q + symp P₂ Q := by
  simp only [symp, Finsupp.sum]
  have h12 : ∑ x ∈ (P₁ + P₂).support, sym1 ((P₁ + P₂) x) (Q x) =
      ∑ x ∈ P₁.support ∪ P₂.support, sym1 (P₁ x + P₂ x) (Q x) := by
    rw [Finset.sum_subset Finsupp.support_add]
    · exact Finset.sum_congr rfl fun x _ => by simp
    · intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx, sym1]
  have h1 : ∑ x ∈ P₁.support, sym1 (P₁ x) (Q x) =
      ∑ x ∈ P₁.support ∪ P₂.support, sym1 (P₁ x) (Q x) := by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := P₂.support))]
    intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx, sym1]
  have h2 : ∑ x ∈ P₂.support, sym1 (P₂ x) (Q x) =
      ∑ x ∈ P₁.support ∪ P₂.support, sym1 (P₂ x) (Q x) := by
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := P₁.support))]
    intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx, sym1]
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => sym1_add_left (P₁ x) (P₂ x) (Q x)

private lemma symp_add_right {Ω : Type*} (P Q₁ Q₂ : Pauli Ω) :
    symp P (Q₁ + Q₂) = symp P Q₁ + symp P Q₂ := by
  rw [symp_comm, symp_add_left, symp_comm Q₁ P, symp_comm Q₂ P]

private lemma symp_zero_left {Ω : Type*} (Q : Pauli Ω) : symp 0 Q = 0 := by simp [symp]

private lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  rw [symp_comm, symp_zero_left]

private lemma symp_smul_left {Ω : Type*} (k : ZMod 2) (P Q : Pauli Ω) :
    symp (k • P) Q = k * symp P Q := by
  simp only [symp, Finsupp.sum]
  rw [Finset.sum_subset Finsupp.support_smul]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp [sym1_smul_left]
  · intro x _ hx; simp [Finsupp.notMem_support_iff.mp hx, sym1]

private lemma symp_smul_right {Ω : Type*} (k : ZMod 2) (P Q : Pauli Ω) :
    symp P (k • Q) = k * symp P Q := by
  rw [symp_comm, symp_smul_left, symp_comm]

private lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (f : ι → Pauli Ω) (Q : Pauli Ω) :
    symp (∑ i ∈ s, f i) Q = ∑ i ∈ s, symp (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, symp_add_left, ih, Finset.sum_insert ha]

private lemma symp_sum_right {Ω ι : Type*} (P : Pauli Ω) (s : Finset ι) (f : ι → Pauli Ω) :
    symp P (∑ i ∈ s, f i) = ∑ i ∈ s, symp P (f i) := by
  rw [symp_comm, symp_sum_left]
  exact Finset.sum_congr rfl fun i _ => symp_comm (f i) P

private lemma symp_pauliAt {Ω : Type*} (τ1 τ2 : PauliType) (x1 x2 : Ω) :
    symp (pauliAt τ1 x1) (pauliAt τ2 x2) = if x1 = x2 then sym1 τ1.vec τ2.vec else 0 := by
  simp only [symp, pauliAt, single]
  rw [Finsupp.sum_single_index]
  · by_cases h : x1 = x2
    · subst h; simp
    · simp [h, sym1]
  · simp [sym1]

private lemma sym1_XX : sym1 PauliType.X.vec PauliType.X.vec = 0 := by decide
private lemma sym1_YY : sym1 PauliType.Y.vec PauliType.Y.vec = 0 := by decide
private lemma sym1_ZZ : sym1 PauliType.Z.vec PauliType.Z.vec = 0 := by decide
private lemma sym1_XY : sym1 PauliType.X.vec PauliType.Y.vec = 1 := by decide
private lemma sym1_YX : sym1 PauliType.Y.vec PauliType.X.vec = 1 := by decide
private lemma sym1_XZ : sym1 PauliType.X.vec PauliType.Z.vec = 1 := by decide
private lemma sym1_ZX : sym1 PauliType.Z.vec PauliType.X.vec = 1 := by decide
private lemma sym1_YZ : sym1 PauliType.Y.vec PauliType.Z.vec = 1 := by decide
private lemma sym1_ZY : sym1 PauliType.Z.vec PauliType.Y.vec = 1 := by decide

private lemma symp_ofType {Ω : Type*} (τ : PauliType) (u v : Ω →₀ ZMod 2) :
    symp (ofType τ u) (ofType τ v) = 0 := by
  simp only [symp, ofType, Finsupp.sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [Finsupp.mapRange_apply, sym1_smul_left]
  have hself : sym1 τ.vec τ.vec = 0 := by cases τ <;> decide
  rw [sym1_comm, sym1_smul_left, sym1_comm, hself, mul_zero, mul_zero]

private lemma relabel_add {X Y : Type*} (σ : X → Y) (P Q : Pauli X) :
    relabel σ (P + Q) = relabel σ P + relabel σ Q :=
  Finsupp.mapDomain_add

private lemma relabel_smul {X Y : Type*} (σ : X → Y) (k : ZMod 2) (P : Pauli X) :
    relabel σ (k • P) = k • relabel σ P :=
  Finsupp.mapDomain_smul k P

private lemma relabel_sum {X Y ι : Type*} (σ : X → Y) (s : Finset ι) (f : ι → Pauli X) :
    relabel σ (∑ i ∈ s, f i) = ∑ i ∈ s, relabel σ (f i) :=
  map_sum (Finsupp.mapDomain.addMonoidHom σ) f s

private lemma relabel_pauliAt {X Y : Type*} (σ : X → Y) (τ : PauliType) (x : X) :
    relabel σ (pauliAt τ x) = pauliAt τ (σ x) := by
  simp [relabel, pauliAt, single]

private lemma relabel_relabel {X Y Z : Type*} (f : Y → Z) (g : X → Y) (P : Pauli X) :
    relabel f (relabel g P) = relabel (f ∘ g) P :=
  Finsupp.mapDomain_comp.symm

private lemma hgpT_comm {Q1 C1 Q2 C2 : Type} [Fintype Q1] [Fintype C1] [Fintype Q2] [Fintype C2]
    (H1 : Matrix C1 Q1 (ZMod 2)) (H2 : Matrix C2 Q2 (ZMod 2)) :
    PairwiseCommute (hgpT H1 H2) := by
  intro i j
  rcases i with ⟨q1, c2⟩ | ⟨c1, q2⟩ <;> rcases j with ⟨q1', c2'⟩ | ⟨c1', q2'⟩
  · simp only [hgpT, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY]
  · simp only [hgpT, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY, sym1_XY, sym1_YX, ite_and, mul_ite]
    simpa [mul_comm] using zmod2_add_self (H1 c1' q1 * H2 c2 q2')
  · simp only [hgpT, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY, sym1_XY, sym1_YX, ite_and, mul_ite]
    simpa [mul_comm] using zmod2_add_self (H1 c1 q1' * H2 c2' q2)
  · simp only [hgpT, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY]

private lemma hgpS_comm {Q1 C1 Q2 C2 : Type} [Fintype Q1] [Fintype C1] [Fintype Q2] [Fintype C2]
    (H1 : Matrix C1 Q1 (ZMod 2)) (H2 : Matrix C2 Q2 (ZMod 2)) :
    PairwiseCommute (hgpS H1 H2) := by
  intro i j
  rcases i with ⟨q1, q2⟩ | ⟨c1, c2⟩ <;> rcases j with ⟨q1', q2'⟩ | ⟨c1', c2'⟩
  · simp only [hgpS, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY]
  · simp only [hgpS, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY, sym1_XY, sym1_YX, ite_and, mul_ite]
    simpa [mul_comm] using zmod2_add_self (H1 c1' q1 * H2 c2' q2)
  · simp only [hgpS, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY, sym1_XY, sym1_YX, ite_and, mul_ite]
    simpa [mul_comm] using zmod2_add_self (H1 c1 q1' * H2 c2 q2')
  · simp only [hgpS, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XX, sym1_YY]

private lemma xyz_comm_preserving {Q1 C1 Q2 C2 : Type} [Fintype Q1] [Fintype C1]
    [Fintype Q2] [Fintype C2] (H1 : Matrix C1 Q1 (ZMod 2)) (H2 : Matrix C2 Q2 (ZMod 2)) :
    IsCommPreserving (xyzAlgGens H1 H2) (xyzGammaZ H1 H2) := by
  intro i j
  rcases i with x | y <;> rcases j with x' | y'
  · simp only [xyzGammaZ, xyzAlgGens, Sum.elim_inl, symp_pauliAt, sym1_ZZ, ite_self]
    exact (hgpT_comm H1 H2 x x').symm
  · rcases x with ⟨q1, c2⟩ | ⟨c1, q2⟩ <;> rcases y' with ⟨q1', q2'⟩ | ⟨c1', c2'⟩ <;>
      · simp only [xyzGammaZ, xyzAlgGens, Sum.elim_inl, Sum.elim_inr, hgpS, hgpT,
          symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
          symp_smul_left, symp_smul_right, symp_pauliAt]
        simp [sym1_ZX, sym1_ZY, sym1_XZ, sym1_YZ, ite_and]
  · rcases y with ⟨q1, q2⟩ | ⟨c1, c2⟩ <;> rcases x' with ⟨q1', c2'⟩ | ⟨c1', q2'⟩ <;>
      · simp only [xyzGammaZ, xyzAlgGens, Sum.elim_inl, Sum.elim_inr, hgpS, hgpT,
          symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
          symp_smul_left, symp_smul_right, symp_pauliAt]
        simp [sym1_ZX, sym1_ZY, sym1_XZ, sym1_YZ, ite_and]
  · simp only [xyzGammaZ, xyzAlgGens, Sum.elim_inr, symp_pauliAt, sym1_ZZ, ite_self]
    exact hgpS_comm H1 H2 y y'

private lemma sum_zop_support {Q3 : Type} [Fintype Q3] {Ω : Type*}
    (v : Q3 → ZMod 2) (F : Q3 → Pauli Ω) :
    ∑ q3 ∈ (Zop (Finsupp.equivFunOnFinite.symm v)).support, F q3 =
      ∑ q3 : Q3, v q3 • F q3 := by
  have hsupp : (Zop (Finsupp.equivFunOnFinite.symm v)).support =
      Finset.univ.filter (fun q3 => v q3 ≠ 0) := by
    ext q3
    simp only [Finsupp.mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Zop, ofType, Finsupp.mapRange_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    rcases zmod2_eq_zero_or_one (v q3) with h0 | h1
    · simp [h0]
    · simp [h1, PauliType.vec]
  rw [hsupp]
  have h1 : ∑ q3 ∈ Finset.univ.filter (fun q3 => v q3 ≠ 0), F q3 =
      ∑ q3 ∈ Finset.univ.filter (fun q3 => v q3 ≠ 0), v q3 • F q3 := by
    refine Finset.sum_congr rfl fun q3 hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [(zmod2_eq_zero_or_one (v q3)).resolve_left hq, one_smul]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q3 _ => ?_
  by_cases hq : v q3 = 0 <;> simp [hq]

private lemma sum_filter_ne_zero {C3 : Type} [Fintype C3] {Ω : Type*}
    (v : C3 → ZMod 2) (F : C3 → Pauli Ω) :
    ∑ c3 ∈ Finset.univ.filter (fun c3 => v c3 ≠ 0), F c3 = ∑ c3 : C3, v c3 • F c3 := by
  have h1 : ∑ c3 ∈ Finset.univ.filter (fun c3 => v c3 ≠ 0), F c3 =
      ∑ c3 ∈ Finset.univ.filter (fun c3 => v c3 ≠ 0), v c3 • F c3 := by
    refine Finset.sum_congr rfl fun c3 hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [(zmod2_eq_zero_or_one (v c3)).resolve_left hc, one_smul]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c3 _ => ?_
  by_cases hc : v c3 = 0 <;> simp [hc]

theorem solution {Q1 C1 Q2 C2 Q3 C3 : Type} [Fintype Q1] [Fintype C1] [Fintype Q2]
    [Fintype C2] [Fintype Q3] [Fintype C3] (H1 : Matrix C1 Q1 (ZMod 2))
    (H2 : Matrix C2 Q2 (ZMod 2)) (H3 : Matrix C3 Q3 (ZMod 2)) :
    PairwiseCommute (hgpT H1 H2) ∧
    IsCommPreserving (xyzAlgGens H1 H2) (xyzGammaZ H1 H2) ∧
    (xyzCL H1 H2 H3).IsValid ∧ Function.Bijective (xyzQubitMap H1 H2 H3) ∧
    (∀ q1 q2 c3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hSwitch c3 (Sum.inl (q1, q2))) =
      xyzStab H1 H2 H3 (.inr (.inr (.inl (q1, q2, c3))))) ∧
    (∀ c1 c2 c3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hSwitch c3 (Sum.inr (c1, c2))) =
      xyzStab H1 H2 H3 (.inr (.inr (.inr (c1, c2, c3))))) ∧
    (∀ q1 c2 q3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hKeep (Sum.inl (q1, c2)) q3) =
      xyzStab H1 H2 H3 (.inr (.inl (q1, c2, q3)))) ∧
    (∀ c1 q2 q3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hKeep (Sum.inr (c1, q2)) q3) =
      xyzStab H1 H2 H3 (.inl (c1, q2, q3))) ∧
    Submodule.map (relabelL (xyzQubitMap H1 H2 H3)) (xyzCL H1 H2 H3).group =
      Submodule.span (ZMod 2) (Set.range (xyzStab H1 H2 H3)) := by
  have hT := hgpT_comm H1 H2
  have hCP := xyz_comm_preserving H1 H2
  have hVal : (xyzCL H1 H2 H3).IsValid := by
    refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
    · intro c3 c3'; exact symp_ofType .Z _ _
    · intro c3; exact ⟨_, rfl⟩
    · intro c3 (y : Q1 × Q2 ⊕ C1 × C2)
      refine ⟨Finsupp.single y 1, ?_⟩
      dsimp only [xyzCL, pauliAt, single, ofType]
      rw [Finsupp.mapRange_single, one_smul]
    · intro _; exact hCP
    · intro q3 c3
      simp only [xyzCL, Finset.mem_filter, Finset.mem_univ, true_and,
        Finsupp.mem_support_iff, Zop, ofType, Finsupp.mapRange_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      rcases zmod2_eq_zero_or_one (H3 c3 q3) with h0 | h1
      · simp [h0]
      · simp [h1, PauliType.vec]
  have hBij : Function.Bijective (xyzQubitMap H1 H2 H3) := by
    let inv : XYZQubit Q1 C1 Q2 C2 Q3 C3 → (xyzCL H1 H2 H3).Qubit
      | .inl (q1, q2, q3) => .inl (.inl (q1, q2), q3)
      | .inr (.inl (c1, c2, q3)) => .inl (.inr (c1, c2), q3)
      | .inr (.inr (.inl (c1, q2, c3))) => .inr ⟨c3, .inr (c1, q2)⟩
      | .inr (.inr (.inr (q1, c2, c3))) => .inr ⟨c3, .inl (q1, c2)⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro x
      rcases x with ⟨⟨q1, q2⟩ | ⟨c1, c2⟩, q3⟩ | ⟨c3, ⟨q1, c2⟩ | ⟨c1, q2⟩⟩ <;> rfl
    · intro y
      rcases y with ⟨q1, q2, q3⟩ | ⟨c1, c2, q3⟩ | ⟨c1, q2, c3⟩ | ⟨q1, c2, c3⟩ <;> rfl
  have hSw1 : ∀ q1 q2 c3, relabel (xyzQubitMap H1 H2 H3)
      ((xyzCL H1 H2 H3).hSwitch c3 (Sum.inl (q1, q2))) =
      xyzStab H1 H2 H3 (.inr (.inr (.inl (q1, q2, c3)))) := by
    intro q1 q2 c3
    dsimp only [CLData.hSwitch]
    rw [relabel_add, relabel_sum]
    have haux : relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).aux c3 ((xyzCL H1 H2 H3).Γ c3 (Sum.inr (Sum.inl (q1, q2))))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inr ⟨c3, x⟩))
          ((xyzCL H1 H2 H3).Γ c3 (Sum.inr (Sum.inl (q1, q2)))) := by
      rw [CLData.aux, relabel_relabel]; rfl
    have hlay : ∀ q3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).lay q3 ((xyzCL H1 H2 H3).e c3 (Sum.inl (q1, q2)))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inl (x, q3)))
          ((xyzCL H1 H2 H3).e c3 (Sum.inl (q1, q2))) := fun q3 => by
      rw [CLData.lay, relabel_relabel]; rfl
    rw [haux]; simp_rw [hlay]
    simp only [xyzCL, xyzGammaZ, hgpS, xyzStab, relabel_add, relabel_sum, relabel_smul,
      relabel_pauliAt, xyzQubitMap]
    rw [sum_zop_support (fun q3 => H3 c3 q3) (fun q3 => pauliAt .Z (Sum.inl (q1, q2, q3)))]
    abel
  have hSw2 : ∀ c1 c2 c3, relabel (xyzQubitMap H1 H2 H3)
      ((xyzCL H1 H2 H3).hSwitch c3 (Sum.inr (c1, c2))) =
      xyzStab H1 H2 H3 (.inr (.inr (.inr (c1, c2, c3)))) := by
    intro c1 c2 c3
    dsimp only [CLData.hSwitch]
    rw [relabel_add, relabel_sum]
    have haux : relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).aux c3 ((xyzCL H1 H2 H3).Γ c3 (Sum.inr (Sum.inr (c1, c2))))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inr ⟨c3, x⟩))
          ((xyzCL H1 H2 H3).Γ c3 (Sum.inr (Sum.inr (c1, c2)))) := by
      rw [CLData.aux, relabel_relabel]; rfl
    have hlay : ∀ q3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).lay q3 ((xyzCL H1 H2 H3).e c3 (Sum.inr (c1, c2)))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inl (x, q3)))
          ((xyzCL H1 H2 H3).e c3 (Sum.inr (c1, c2))) := fun q3 => by
      rw [CLData.lay, relabel_relabel]; rfl
    rw [haux]; simp_rw [hlay]
    simp only [xyzCL, xyzGammaZ, hgpS, xyzStab, relabel_add, relabel_sum, relabel_smul,
      relabel_pauliAt, xyzQubitMap]
    rw [sum_zop_support (fun q3 => H3 c3 q3)
      (fun q3 => pauliAt .Z (Sum.inr (Sum.inl (c1, c2, q3))))]
    abel
  have hKp1 : ∀ q1 c2 q3, relabel (xyzQubitMap H1 H2 H3)
      ((xyzCL H1 H2 H3).hKeep (Sum.inl (q1, c2)) q3) =
      xyzStab H1 H2 H3 (.inr (.inl (q1, c2, q3))) := by
    intro q1 c2 q3
    dsimp only [CLData.hKeep]
    rw [relabel_add, relabel_sum]
    have hlay : relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).lay q3 ((xyzCL H1 H2 H3).h (Sum.inl (q1, c2)))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inl (x, q3)))
          ((xyzCL H1 H2 H3).h (Sum.inl (q1, c2))) := by
      rw [CLData.lay, relabel_relabel]; rfl
    have haux : ∀ s, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).aux s ((xyzCL H1 H2 H3).Γ s (Sum.inl (Sum.inl (q1, c2))))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inr ⟨s, x⟩))
          ((xyzCL H1 H2 H3).Γ s (Sum.inl (Sum.inl (q1, c2)))) := fun s => by
      rw [CLData.aux, relabel_relabel]; rfl
    rw [hlay]; simp_rw [haux]
    simp only [xyzCL, xyzGammaZ, hgpT, xyzStab, relabel_add, relabel_sum, relabel_smul,
      relabel_pauliAt, xyzQubitMap, Finset.sum_filter]
    have hZ : (∑ x : C3, if H3 x q3 ≠ 0 then
          pauliAt PauliType.Z (Sum.inr (Sum.inr (Sum.inr (q1, c2, x))) : XYZQubit Q1 C1 Q2 C2 Q3 C3)
          else 0) =
        ∑ c3 : C3, H3 c3 q3 •
          pauliAt PauliType.Z (Sum.inr (Sum.inr (Sum.inr (q1, c2, c3))) : XYZQubit Q1 C1 Q2 C2 Q3 C3) := by
      refine Finset.sum_congr rfl fun c3 _ => ?_
      rcases zmod2_eq_zero_or_one (H3 c3 q3) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hZ]; abel
  have hKp2 : ∀ c1 q2 q3, relabel (xyzQubitMap H1 H2 H3)
      ((xyzCL H1 H2 H3).hKeep (Sum.inr (c1, q2)) q3) =
      xyzStab H1 H2 H3 (.inl (c1, q2, q3)) := by
    intro c1 q2 q3
    dsimp only [CLData.hKeep]
    rw [relabel_add, relabel_sum]
    have hlay : relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).lay q3 ((xyzCL H1 H2 H3).h (Sum.inr (c1, q2)))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inl (x, q3)))
          ((xyzCL H1 H2 H3).h (Sum.inr (c1, q2))) := by
      rw [CLData.lay, relabel_relabel]; rfl
    have haux : ∀ s, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).aux s ((xyzCL H1 H2 H3).Γ s (Sum.inl (Sum.inr (c1, q2))))) =
        relabel (fun x => xyzQubitMap H1 H2 H3 (.inr ⟨s, x⟩))
          ((xyzCL H1 H2 H3).Γ s (Sum.inl (Sum.inr (c1, q2)))) := fun s => by
      rw [CLData.aux, relabel_relabel]; rfl
    rw [hlay]; simp_rw [haux]
    simp only [xyzCL, xyzGammaZ, hgpT, xyzStab, relabel_add, relabel_sum, relabel_smul,
      relabel_pauliAt, xyzQubitMap, Finset.sum_filter]
    have hZ : (∑ x : C3, if H3 x q3 ≠ 0 then
          pauliAt PauliType.Z (Sum.inr (Sum.inr (Sum.inl (c1, q2, x))) : XYZQubit Q1 C1 Q2 C2 Q3 C3)
          else 0) =
        ∑ c3 : C3, H3 c3 q3 •
          pauliAt PauliType.Z (Sum.inr (Sum.inr (Sum.inl (c1, q2, c3))) : XYZQubit Q1 C1 Q2 C2 Q3 C3) := by
      refine Finset.sum_congr rfl fun c3 _ => ?_
      rcases zmod2_eq_zero_or_one (H3 c3 q3) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hZ]
  refine ⟨hT, hCP, hVal, hBij, hSw1, hSw2, hKp1, hKp2, ?_⟩
  rw [CLData.group, Submodule.map_span]
  congr 1
  ext P
  simp only [Set.mem_image, Set.mem_union, CLData.switchSet, Set.mem_ofPred_eq, Set.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨Q, ⟨c3, y, rfl⟩ | ⟨t, q3, rfl⟩, rfl⟩
    · rcases y with ⟨q1, q2⟩ | ⟨c1, c2⟩
      · exact ⟨.inr (.inr (.inl (q1, q2, c3))), (hSw1 q1 q2 c3).symm⟩
      · exact ⟨.inr (.inr (.inr (c1, c2, c3))), (hSw2 c1 c2 c3).symm⟩
    · rcases t with ⟨q1, c2⟩ | ⟨c1, q2⟩
      · exact ⟨.inr (.inl (q1, c2, q3)), (hKp1 q1 c2 q3).symm⟩
      · exact ⟨.inl (c1, q2, q3), (hKp2 c1 q2 q3).symm⟩
  · rintro ⟨x, rfl⟩
    rcases x with ⟨c1, q2, q3⟩ | ⟨q1, c2, q3⟩ | ⟨q1, q2, c3⟩ | ⟨c1, c2, c3⟩
    · exact ⟨(xyzCL H1 H2 H3).hKeep (.inr (c1, q2)) q3, Or.inr ⟨.inr (c1, q2), q3, rfl⟩,
        hKp2 c1 q2 q3⟩
    · exact ⟨(xyzCL H1 H2 H3).hKeep (.inl (q1, c2)) q3, Or.inr ⟨.inl (q1, c2), q3, rfl⟩,
        hKp1 q1 c2 q3⟩
    · exact ⟨(xyzCL H1 H2 H3).hSwitch c3 (.inl (q1, q2)), Or.inl ⟨c3, .inl (q1, q2), rfl⟩,
        hSw1 q1 q2 c3⟩
    · exact ⟨(xyzCL H1 H2 H3).hSwitch c3 (.inr (c1, c2)), Or.inl ⟨c3, .inr (c1, c2), rfl⟩,
        hSw2 c1 c2 c3⟩
