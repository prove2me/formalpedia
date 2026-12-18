-- Prove2me | solution 1 for CoupledLayerCodes.chamon_coupled_layer
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:41:06.911824+00:00
-- url     : https://prove2.me/submissions/a6d93586-9f48-46d4-83cb-0aac35978152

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
    simp [sym1_XY, sym1_YX, ite_and, mul_ite]
    simpa [mul_comm] using zmod2_add_self (H1 c1' q1 * H2 c2 q2')
  · simp only [hgpT, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XY, sym1_YX, ite_and, mul_ite]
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
    simp [sym1_XY, sym1_YX, ite_and, mul_ite]
    simpa [mul_comm] using zmod2_add_self (H1 c1' q1 * H2 c2' q2)
  · simp only [hgpS, symp_add_left, symp_add_right, symp_sum_left, symp_sum_right,
      symp_smul_left, symp_smul_right, symp_pauliAt]
    simp [sym1_XY, sym1_YX, ite_and, mul_ite]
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

private lemma dblQ_val (L : ℕ) [NeZero L] (q : ZMod L) :
    (dblQ L q).val = 2 * q.val := by
  have hlt : 2 * q.val < 2 * L := by have := ZMod.val_lt q; omega
  have hcast : dblQ L q = ((2 * q.val : ℕ) : ZMod (2 * L)) := by
    simp [dblQ, Nat.cast_mul]
  rw [hcast, ZMod.val_natCast_of_lt hlt]

private lemma dblC_val (L : ℕ) [NeZero L] (c : ZMod L) :
    (dblC L c).val = 2 * c.val + 1 := by
  have hlt : 2 * c.val + 1 < 2 * L := by have := ZMod.val_lt c; omega
  have hcast : dblC L c = ((2 * c.val + 1 : ℕ) : ZMod (2 * L)) := by
    simp [dblC, Nat.cast_mul]
  rw [hcast, ZMod.val_natCast_of_lt hlt]

private lemma dblQ_mod2 (L : ℕ) [NeZero L] (q : ZMod L) : (dblQ L q).val % 2 = 0 := by
  rw [dblQ_val]; omega

private lemma dblC_mod2 (L : ℕ) [NeZero L] (c : ZMod L) : (dblC L c).val % 2 = 1 := by
  rw [dblC_val]; omega

private lemma dblQ_inj (L : ℕ) [NeZero L] : Function.Injective (dblQ L) := by
  intro a b h
  have hv := congr_arg ZMod.val h
  rw [dblQ_val, dblQ_val] at hv
  exact ZMod.val_injective L (by omega)

private lemma dblC_inj (L : ℕ) [NeZero L] : Function.Injective (dblC L) := by
  intro a b h
  have hv := congr_arg ZMod.val h
  rw [dblC_val, dblC_val] at hv
  exact ZMod.val_injective L (by omega)

private lemma dblQ_ne_dblC (L : ℕ) [NeZero L] (q c : ZMod L) : dblQ L q ≠ dblC L c := by
  intro h
  have hv := congr_arg (fun x => ZMod.val x % 2) h
  rw [dblQ_mod2, dblC_mod2] at hv
  omega

private lemma exists_dblQ_of_mod2_eq_zero (L : ℕ) [NeZero L] (x : ZMod (2 * L))
    (hx : x.val % 2 = 0) : ∃ q : ZMod L, dblQ L q = x := by
  have hlt : x.val / 2 < L := by have := ZMod.val_lt x; omega
  refine ⟨((x.val / 2 : ℕ) : ZMod L), ZMod.val_injective (2 * L) ?_⟩
  rw [dblQ_val, ZMod.val_natCast_of_lt hlt]
  omega

private lemma exists_dblC_of_mod2_eq_one (L : ℕ) [NeZero L] (x : ZMod (2 * L))
    (hx : x.val % 2 = 1) : ∃ c : ZMod L, dblC L c = x := by
  have hlt : x.val / 2 < L := by have := ZMod.val_lt x; omega
  refine ⟨((x.val / 2 : ℕ) : ZMod L), ZMod.val_injective (2 * L) ?_⟩
  rw [dblC_val, ZMod.val_natCast_of_lt hlt]
  omega

private lemma dblC_sub_one (L : ℕ) (c : ZMod L) : dblC L c - 1 = dblQ L c := by
  simp [dblC, dblQ]

private lemma dblC_add_one (L : ℕ) [NeZero L] (c : ZMod L) : dblC L c + 1 = dblQ L (c + 1) := by
  have hL : 0 < L := NeZero.pos L
  have hc : c.val < L := ZMod.val_lt c
  have hcast : c + 1 = ((c.val + 1 : ℕ) : ZMod L) := by simp
  have hval : (c + 1).val = (c.val + 1) % L := by
    rw [hcast, ZMod.val_natCast]
  by_cases htop : c.val + 1 = L
  · have hv0 : (c + 1).val = 0 := by rw [hval, htop, Nat.mod_self]
    simp only [dblC, dblQ, hv0, Nat.cast_zero, mul_zero]
    have h2L : (2 : ZMod (2 * L)) * (c.val : ZMod (2 * L)) + 1 + 1 =
        ((2 * L : ℕ) : ZMod (2 * L)) := by
      have hct : ((c.val + 1 : ℕ) : ZMod (2 * L)) = (L : ZMod (2 * L)) := congrArg Nat.cast htop
      push_cast at hct ⊢
      linear_combination 2 * hct
    rw [h2L, ZMod.natCast_self]
  · have hlt : c.val + 1 < L := by omega
    have hv1 : (c + 1).val = c.val + 1 := by rw [hval, Nat.mod_eq_of_lt hlt]
    simp only [dblC, dblQ, hv1, Nat.cast_add, Nat.cast_one]
    ring

private lemma dblQ_add_one (L : ℕ) (q : ZMod L) : dblQ L q + 1 = dblC L q := rfl

private lemma dblQ_sub_one (L : ℕ) [NeZero L] (q : ZMod L) : dblQ L q - 1 = dblC L (q - 1) := by
  symm
  rw [eq_sub_iff_add_eq, dblC_add_one, sub_add_cancel]

private lemma repCheck_sum_q {Ω : Type*} (L : ℕ) [NeZero L] (c : ZMod L) (P : ZMod L → Pauli Ω) :
    (∑ q : ZMod L, repCheck L c q • P q) = P c + P (c + 1) := by
  have h1 : ∀ q : ZMod L, repCheck L c q • P q =
      (if q = c then P q else 0) + (if q = c + 1 then P q else 0) := by
    intro q
    simp only [repCheck, add_smul]
    congr 1 <;> split_ifs <;> simp
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma repCheck_sum_c {Ω : Type*} (L : ℕ) [NeZero L] (q : ZMod L) (P : ZMod L → Pauli Ω) :
    (∑ c : ZMod L, repCheck L c q • P c) = P q + P (q - 1) := by
  have h1 : ∀ c : ZMod L, repCheck L c q • P c =
      (if c = q then P c else 0) + (if c = q - 1 then P c else 0) := by
    intro c
    have hq1 : (q = c) ↔ (c = q) := eq_comm
    have hq2 : (q = c + 1) ↔ (c = q - 1) := by
      constructor <;> intro h <;> simp [h]
    simp only [repCheck, hq1, hq2, add_smul]
    congr 1 <;> split_ifs <;> simp
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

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

private lemma xyz_group_eq {Q1 C1 Q2 C2 Q3 C3 : Type} [Fintype Q1] [Fintype C1] [Fintype Q2]
    [Fintype C2] [Fintype Q3] [Fintype C3] (H1 : Matrix C1 Q1 (ZMod 2))
    (H2 : Matrix C2 Q2 (ZMod 2)) (H3 : Matrix C3 Q3 (ZMod 2)) :
    Submodule.map (relabelL (xyzQubitMap H1 H2 H3)) (xyzCL H1 H2 H3).group =
      Submodule.span (ZMod 2) (Set.range (xyzStab H1 H2 H3)) := by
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

theorem solution (L1 L2 L3 : ℕ) [NeZero L1] [NeZero L2] [NeZero L3]
    (h1 : 2 ≤ L1) (h2 : 2 ≤ L2) (h3 : 2 ≤ L3) :
    IsCommPreserving (xyzAlgGens (repCheck L1) (repCheck L2))
      (xyzGammaZ (repCheck L1) (repCheck L2)) ∧
    Function.Injective (chamonQubitMap L1 L2 L3) ∧
    Set.range (chamonQubitMap L1 L2 L3) =
      {s | Even (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2)} ∧
    Function.Injective (chamonCheckMap L1 L2 L3) ∧
    Set.range (chamonCheckMap L1 L2 L3) =
      {s | Odd (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2)} ∧
    (∀ x, relabel (chamonQubitMap L1 L2 L3)
        (xyzStab (repCheck L1) (repCheck L2) (repCheck L3) x) =
      chamonStab L1 L2 L3 (chamonCheckMap L1 L2 L3 x)) ∧
    Submodule.map
        (relabelL (chamonQubitMap L1 L2 L3 ∘
          xyzQubitMap (repCheck L1) (repCheck L2) (repCheck L3)))
        (xyzCL (repCheck L1) (repCheck L2) (repCheck L3)).group =
      Submodule.span (ZMod 2)
        {P | ∃ s : ChamonSite L1 L2 L3,
          Odd (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2) ∧ P = chamonStab L1 L2 L3 s} := by
  have _ := h1; have _ := h2; have _ := h3
  have hCP := xyz_comm_preserving (repCheck L1) (repCheck L2)
  have hQInj : Function.Injective (chamonQubitMap L1 L2 L3) := by
    intro a b hab
    rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases b with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    simp only [chamonQubitMap, Prod.ext_iff] at hab
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblQ_inj L1 e1, dblQ_inj L2 e2, dblQ_inj L3 e3]
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · exfalso; exact dblQ_ne_dblC L2 a2 b2 hab.2.1
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblC_inj L1 e1, dblC_inj L2 e2, dblQ_inj L3 e3]
    · exfalso; exact dblQ_ne_dblC L2 b2 a2 hab.2.1.symm
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · exfalso; exact dblQ_ne_dblC L2 a2 b2 hab.2.1
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblC_inj L1 e1, dblQ_inj L2 e2, dblC_inj L3 e3]
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · exfalso; exact dblQ_ne_dblC L2 b2 a2 hab.2.1.symm
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblQ_inj L1 e1, dblC_inj L2 e2, dblC_inj L3 e3]
  have hQRng : Set.range (chamonQubitMap L1 L2 L3) =
      {s | Even (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2)} := by
    ext s
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with ⟨q1, q2, q3⟩ | ⟨c1, c2, q3⟩ | ⟨c1, q2, c3⟩ | ⟨q1, c2, c3⟩ <;>
        simp [chamonQubitMap, dblQ_mod2, dblC_mod2]
    · rcases s with ⟨s1, s2, s3⟩
      intro hev
      rcases Nat.mod_two_eq_zero_or_one s1.val with p1 | p1 <;>
      rcases Nat.mod_two_eq_zero_or_one s2.val with p2 | p2 <;>
      rcases Nat.mod_two_eq_zero_or_one s3.val with p3 | p3
      · obtain ⟨q1, rfl⟩ := exists_dblQ_of_mod2_eq_zero L1 s1 p1
        obtain ⟨q2, rfl⟩ := exists_dblQ_of_mod2_eq_zero L2 s2 p2
        obtain ⟨q3, rfl⟩ := exists_dblQ_of_mod2_eq_zero L3 s3 p3
        exact ⟨.inl (q1, q2, q3), rfl⟩
      · simp [p1, p2, p3] at hev
      · simp [p1, p2, p3] at hev
      · obtain ⟨q1, rfl⟩ := exists_dblQ_of_mod2_eq_zero L1 s1 p1
        obtain ⟨c2, rfl⟩ := exists_dblC_of_mod2_eq_one L2 s2 p2
        obtain ⟨c3, rfl⟩ := exists_dblC_of_mod2_eq_one L3 s3 p3
        exact ⟨.inr (.inr (.inr (q1, c2, c3))), rfl⟩
      · simp [p1, p2, p3] at hev
      · obtain ⟨c1, rfl⟩ := exists_dblC_of_mod2_eq_one L1 s1 p1
        obtain ⟨q2, rfl⟩ := exists_dblQ_of_mod2_eq_zero L2 s2 p2
        obtain ⟨c3, rfl⟩ := exists_dblC_of_mod2_eq_one L3 s3 p3
        exact ⟨.inr (.inr (.inl (c1, q2, c3))), rfl⟩
      · obtain ⟨c1, rfl⟩ := exists_dblC_of_mod2_eq_one L1 s1 p1
        obtain ⟨c2, rfl⟩ := exists_dblC_of_mod2_eq_one L2 s2 p2
        obtain ⟨q3, rfl⟩ := exists_dblQ_of_mod2_eq_zero L3 s3 p3
        exact ⟨.inr (.inl (c1, c2, q3)), rfl⟩
      · simp [p1, p2, p3] at hev
        exact absurd hev (by decide)
  have hCInj : Function.Injective (chamonCheckMap L1 L2 L3) := by
    intro a b hab
    rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases b with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    simp only [chamonCheckMap, Prod.ext_iff] at hab
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblC_inj L1 e1, dblQ_inj L2 e2, dblQ_inj L3 e3]
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · exfalso; exact dblQ_ne_dblC L2 a2 b2 hab.2.1
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblQ_inj L1 e1, dblC_inj L2 e2, dblQ_inj L3 e3]
    · exfalso; exact dblQ_ne_dblC L2 b2 a2 hab.2.1.symm
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · exfalso; exact dblQ_ne_dblC L2 a2 b2 hab.2.1
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblQ_inj L1 e1, dblQ_inj L2 e2, dblC_inj L3 e3]
    · exfalso; exact dblQ_ne_dblC L1 a1 b1 hab.1
    · exfalso; exact dblQ_ne_dblC L2 b2 a2 hab.2.1.symm
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · exfalso; exact dblQ_ne_dblC L1 b1 a1 hab.1.symm
    · rcases hab with ⟨e1, e2, e3⟩; rw [dblC_inj L1 e1, dblC_inj L2 e2, dblC_inj L3 e3]
  have hCRng : Set.range (chamonCheckMap L1 L2 L3) =
      {s | Odd (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2)} := by
    ext s
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with ⟨c1, q2, q3⟩ | ⟨q1, c2, q3⟩ | ⟨q1, q2, c3⟩ | ⟨c1, c2, c3⟩ <;>
        · simp [chamonCheckMap, dblQ_mod2, dblC_mod2]; try decide
    · rcases s with ⟨s1, s2, s3⟩
      intro hodd
      rcases Nat.mod_two_eq_zero_or_one s1.val with p1 | p1 <;>
      rcases Nat.mod_two_eq_zero_or_one s2.val with p2 | p2 <;>
      rcases Nat.mod_two_eq_zero_or_one s3.val with p3 | p3
      · simp [p1, p2, p3] at hodd
      · obtain ⟨q1, rfl⟩ := exists_dblQ_of_mod2_eq_zero L1 s1 p1
        obtain ⟨q2, rfl⟩ := exists_dblQ_of_mod2_eq_zero L2 s2 p2
        obtain ⟨c3, rfl⟩ := exists_dblC_of_mod2_eq_one L3 s3 p3
        exact ⟨.inr (.inr (.inl (q1, q2, c3))), rfl⟩
      · obtain ⟨q1, rfl⟩ := exists_dblQ_of_mod2_eq_zero L1 s1 p1
        obtain ⟨c2, rfl⟩ := exists_dblC_of_mod2_eq_one L2 s2 p2
        obtain ⟨q3, rfl⟩ := exists_dblQ_of_mod2_eq_zero L3 s3 p3
        exact ⟨.inr (.inl (q1, c2, q3)), rfl⟩
      · simp [p1, p2, p3] at hodd
        exact absurd hodd (by decide)
      · obtain ⟨c1, rfl⟩ := exists_dblC_of_mod2_eq_one L1 s1 p1
        obtain ⟨q2, rfl⟩ := exists_dblQ_of_mod2_eq_zero L2 s2 p2
        obtain ⟨q3, rfl⟩ := exists_dblQ_of_mod2_eq_zero L3 s3 p3
        exact ⟨.inl (c1, q2, q3), rfl⟩
      · simp [p1, p2, p3] at hodd
        exact absurd hodd (by decide)
      · simp [p1, p2, p3] at hodd
        exact absurd hodd (by decide)
      · obtain ⟨c1, rfl⟩ := exists_dblC_of_mod2_eq_one L1 s1 p1
        obtain ⟨c2, rfl⟩ := exists_dblC_of_mod2_eq_one L2 s2 p2
        obtain ⟨c3, rfl⟩ := exists_dblC_of_mod2_eq_one L3 s3 p3
        exact ⟨.inr (.inr (.inr (c1, c2, c3))), rfl⟩
  have hStab : ∀ x, relabel (chamonQubitMap L1 L2 L3)
      (xyzStab (repCheck L1) (repCheck L2) (repCheck L3) x) =
      chamonStab L1 L2 L3 (chamonCheckMap L1 L2 L3 x) := by
    intro x
    rcases x with ⟨c1, q2, q3⟩ | ⟨q1, c2, q3⟩ | ⟨q1, q2, c3⟩ | ⟨c1, c2, c3⟩
    · simp only [xyzStab, chamonCheckMap, chamonStab, relabel_add, relabel_sum, relabel_smul,
        relabel_pauliAt, chamonQubitMap]
      rw [repCheck_sum_q L1 c1 (fun q1 => pauliAt .X (dblQ L1 q1, dblQ L2 q2, dblQ L3 q3)),
        repCheck_sum_c L2 q2 (fun c2 => pauliAt .Y (dblC L1 c1, dblC L2 c2, dblQ L3 q3)),
        repCheck_sum_c L3 q3 (fun c3 => pauliAt .Z (dblC L1 c1, dblQ L2 q2, dblC L3 c3))]
      rw [dblC_sub_one, dblC_add_one, dblQ_sub_one, dblQ_sub_one]
      simp only [dblQ_add_one]
      abel
    · simp only [xyzStab, chamonCheckMap, chamonStab, relabel_add, relabel_sum, relabel_smul,
        relabel_pauliAt, chamonQubitMap]
      rw [repCheck_sum_q L2 c2 (fun q2 => pauliAt .Y (dblQ L1 q1, dblQ L2 q2, dblQ L3 q3)),
        repCheck_sum_c L1 q1 (fun c1 => pauliAt .X (dblC L1 c1, dblC L2 c2, dblQ L3 q3)),
        repCheck_sum_c L3 q3 (fun c3 => pauliAt .Z (dblQ L1 q1, dblC L2 c2, dblC L3 c3))]
      rw [dblC_sub_one, dblC_add_one, dblQ_sub_one, dblQ_sub_one]
      simp only [dblQ_add_one]
      abel
    · simp only [xyzStab, chamonCheckMap, chamonStab, relabel_add, relabel_sum, relabel_smul,
        relabel_pauliAt, chamonQubitMap]
      rw [repCheck_sum_q L3 c3 (fun q3 => pauliAt .Z (dblQ L1 q1, dblQ L2 q2, dblQ L3 q3)),
        repCheck_sum_c L1 q1 (fun c1 => pauliAt .X (dblC L1 c1, dblQ L2 q2, dblC L3 c3)),
        repCheck_sum_c L2 q2 (fun c2 => pauliAt .Y (dblQ L1 q1, dblC L2 c2, dblC L3 c3))]
      rw [dblC_sub_one, dblC_add_one, dblQ_sub_one, dblQ_sub_one]
      simp only [dblQ_add_one]
      abel
    · simp only [xyzStab, chamonCheckMap, chamonStab, relabel_add, relabel_sum, relabel_smul,
        relabel_pauliAt, chamonQubitMap]
      rw [repCheck_sum_q L3 c3 (fun q3 => pauliAt .Z (dblC L1 c1, dblC L2 c2, dblQ L3 q3)),
        repCheck_sum_q L2 c2 (fun q2 => pauliAt .Y (dblC L1 c1, dblQ L2 q2, dblC L3 c3)),
        repCheck_sum_q L1 c1 (fun c1_ => pauliAt .X (dblQ L1 c1_, dblC L2 c2, dblC L3 c3))]
      rw [dblC_sub_one, dblC_add_one, dblC_sub_one, dblC_add_one, dblC_sub_one, dblC_add_one]
      abel
  refine ⟨hCP, hQInj, hQRng, hCInj, hCRng, hStab, ?_⟩
  have hcomp : relabelL (chamonQubitMap L1 L2 L3 ∘
      xyzQubitMap (repCheck L1) (repCheck L2) (repCheck L3)) =
      (relabelL (chamonQubitMap L1 L2 L3)).comp
        (relabelL (xyzQubitMap (repCheck L1) (repCheck L2) (repCheck L3))) := by
    refine LinearMap.ext fun P => ?_
    change relabel (chamonQubitMap L1 L2 L3 ∘ xyzQubitMap (repCheck L1) (repCheck L2) (repCheck L3)) P =
      relabel (chamonQubitMap L1 L2 L3)
        (relabel (xyzQubitMap (repCheck L1) (repCheck L2) (repCheck L3)) P)
    exact (relabel_relabel _ _ P).symm
  rw [hcomp, Submodule.map_comp, xyz_group_eq, Submodule.map_span]
  congr 1
  ext P
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  have hmem : ∀ s : ChamonSite L1 L2 L3,
      Odd (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2) ↔
        s ∈ Set.range (chamonCheckMap L1 L2 L3) := by
    intro s; rw [hCRng]; rfl
  constructor
  · rintro ⟨Q, ⟨x, rfl⟩, rfl⟩
    refine ⟨chamonCheckMap L1 L2 L3 x, (hmem _).mpr ⟨x, rfl⟩, hStab x⟩
  · rintro ⟨s, hs, rfl⟩
    rcases (hmem s).mp hs with ⟨x, rfl⟩
    exact ⟨xyzStab (repCheck L1) (repCheck L2) (repCheck L3) x, ⟨x, rfl⟩, hStab x⟩
