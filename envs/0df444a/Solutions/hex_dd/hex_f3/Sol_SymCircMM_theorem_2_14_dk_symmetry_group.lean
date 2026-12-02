-- Prove2me | solution 1 for SymCircMM.theorem_2_14_dk_symmetry_group
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:16:19.034689+00:00
-- url     : https://prove2.me/submissions/c385fdc9-2bec-43a9-8327-76969dbfb41b

import Mathlib
import Definitions.hex_ee.hex_7a.Def_SymCircMM_dk
import Definitions.hex_4a.hex_55.Def_SymCircMM_Circuit_IsGSymmetric

section
set_option autoImplicit false

namespace SymCircMM.Dev.T214

variable {k : ℕ}

def rep (v : Node k) : Leaf k := fun t => if h : t.val < v.1.val then v.2 ⟨t.val, h⟩ else false

def nodeOf (d : Fin (k + 1)) (b : Leaf k) : Node k :=
  ⟨d, fun t => b ⟨t.val, lt_of_lt_of_le t.isLt (Nat.lt_succ_iff.mp d.isLt)⟩⟩

def Below (v : Node k) (b : Leaf k) : Prop := nodeOf v.1 b = v

theorem nodeOf_eq_iff (d : Fin (k + 1)) (b b' : Leaf k) :
    nodeOf d b = nodeOf d b' ↔ AgreeUpTo d b b' := by
  simp only [nodeOf, Sigma.mk.injEq, heq_eq_eq, true_and, AgreeUpTo]
  constructor
  · intro h t ht
    have := congrFun h ⟨t.val, ht⟩
    simpa using this
  · intro h
    funext t
    exact h ⟨t.val, _⟩ t.isLt

theorem nodeOf_rep (v : Node k) : nodeOf v.1 (rep v) = v := by
  obtain ⟨d, w⟩ := v
  simp only [nodeOf, rep]
  congr 1
  funext t
  simp [t.isLt]

theorem agree_rep_nodeOf (d : Fin (k + 1)) (b : Leaf k) : AgreeUpTo d (rep (nodeOf d b)) b := by
  intro t ht
  simp [rep, nodeOf, ht]

theorem below_iff (v : Node k) (b : Leaf k) : Below v b ↔ AgreeUpTo v.1 b (rep v) := by
  have : Below v b ↔ nodeOf v.1 b = nodeOf v.1 (rep v) := by
    unfold Below; rw [nodeOf_rep]
  rw [this, nodeOf_eq_iff]

theorem agree_symm {i : ℕ} {b b' : Leaf k} (h : AgreeUpTo i b b') : AgreeUpTo i b' b :=
  fun t ht => (h t ht).symm

theorem agree_trans {i : ℕ} {b b' b'' : Leaf k} (h : AgreeUpTo i b b') (h' : AgreeUpTo i b' b'') :
    AgreeUpTo i b b'' := fun t ht => (h t ht).trans (h' t ht)

theorem agree_mono {i i' : ℕ} {b b' : Leaf k} (hi : i ≤ i') (h : AgreeUpTo i' b b') :
    AgreeUpTo i b b' := fun t ht => h t (lt_of_lt_of_le ht hi)

theorem agree_k {d : Fin (k + 1)} (hd : d.val = k) (b b' : Leaf k) :
    AgreeUpTo d b b' ↔ b = b' := by
  constructor
  · intro h; funext t; exact h t (by omega)
  · rintro rfl t _; rfl

theorem below_rep (v : Node k) : Below v (rep v) := nodeOf_rep v

theorem rep_leaf (v : Node k) (h : v.1.val = k) :
    rep v = fun t => v.2 (Fin.cast h.symm t) := by
  funext t
  have : t.val < v.1.val := by omega
  simp only [rep, this, dite_true]
  rfl

def nu (σ : Equiv.Perm (Leaf k)) (v : Node k) : Node k := nodeOf v.1 (σ (rep v))

theorem below_nu {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) (v : Node k) (b : Leaf k) :
    Below (nu σ v) (σ b) ↔ Below v b := by
  show nodeOf v.1 (σ b) = nodeOf v.1 (σ (rep v)) ↔ _
  rw [nodeOf_eq_iff, ← hσ, below_iff]

theorem nu_nu {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) (v : Node k) :
    nu σ⁻¹ (nu σ v) = v := by
  have h1 : Below (nu σ v) (σ (σ⁻¹ (rep (nu σ v)))) := by simpa using below_rep (nu σ v)
  have h2 := (below_nu hσ v _).1 h1
  exact h2

def nuEquiv (σ : Equiv.Perm (Leaf k)) (hσ : σ ∈ treeAut k) : Node k ≃ Node k where
  toFun := nu σ
  invFun := nu σ⁻¹
  left_inv := nu_nu hσ
  right_inv := fun v => by simpa using nu_nu (inv_mem hσ) v


def IsChild (v u : Node k) : Prop := ∃ h : v.1.val ≠ k, ∃ b, u = Node.child v.1 v.2 h b

theorem isChild_iff (v u : Node k) :
    IsChild v u ↔ u.1.val = v.1.val + 1 ∧ AgreeUpTo v.1 (rep u) (rep v) := by
  constructor
  · rintro ⟨h, b, rfl⟩
    obtain ⟨d, w⟩ := v
    refine ⟨rfl, ?_⟩
    intro t ht
    have ht : t.val < d.val := ht
    have ht' : t.val < d.val + 1 := by omega
    have : (⟨t.val, ht'⟩ : Fin (d.val + 1)) = Fin.castSucc ⟨t.val, ht⟩ := rfl
    simp only [rep, Node.child, ht, ht', dite_true, this, Fin.snoc_castSucc]
  · rintro ⟨hd, hag⟩
    obtain ⟨d, w⟩ := v
    obtain ⟨⟨e, he⟩, z⟩ := u
    simp only at hd
    subst hd
    refine ⟨by simp only; omega, z (Fin.last _), ?_⟩
    simp only [Node.child, Sigma.mk.injEq, heq_eq_eq, true_and]
    funext t
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp
    · rw [Fin.snoc_castSucc]
      have ht : t.val < d.val := t.isLt
      have ht' : t.val < d.val + 1 := by omega
      have := hag ⟨t.val, by omega⟩ ht
      simp only [rep, ht, ht', dite_true] at this
      exact this

theorem mem_A (a b i l : Leaf k) (v : Node k) :
    dkA a b ∈ dkChildren k (dkG i l v) ↔ v.1.val = k ∧ a = i ∧ b = rep v := by
  obtain ⟨d, w⟩ := v
  by_cases h : d.val = k
  · have hr := rep_leaf ⟨d, w⟩ h
    simp only at hr
    simp [dkChildren, dkG, dkA, dkB, h, hr]
  · simp [dkChildren, dkG, dkA, h]

theorem mem_B (a b i l : Leaf k) (v : Node k) :
    dkB a b ∈ dkChildren k (dkG i l v) ↔ v.1.val = k ∧ a = rep v ∧ b = l := by
  obtain ⟨d, w⟩ := v
  by_cases h : d.val = k
  · have hr := rep_leaf ⟨d, w⟩ h
    simp only at hr
    simp [dkChildren, dkG, dkA, dkB, h, hr]
  · simp [dkChildren, dkG, dkB, h]

theorem mem_G (a b i l : Leaf k) (u v : Node k) :
    dkG a b u ∈ dkChildren k (dkG i l v) ↔ a = i ∧ b = l ∧ IsChild v u := by
  obtain ⟨d, w⟩ := v
  by_cases h : d.val = k
  · simp [dkChildren, dkG, dkA, dkB, h, IsChild]
  · simp [dkChildren, dkG, h, IsChild]
    tauto


theorem nu_child {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) {v u : Node k}
    (h : IsChild v u) : IsChild (nu σ v) (nu σ u) := by
  rw [isChild_iff] at h ⊢
  obtain ⟨hd, hag⟩ := h
  refine ⟨hd, ?_⟩
  have h1 : AgreeUpTo v.1 (rep (nu σ u)) (σ (rep u)) :=
    agree_mono (by omega) (agree_rep_nodeOf u.1 (σ (rep u)))
  have h2 : AgreeUpTo v.1 (σ (rep u)) (σ (rep v)) := (hσ v.1 _ _).1 hag
  have h3 : AgreeUpTo v.1 (σ (rep v)) (rep (nu σ v)) :=
    agree_symm (agree_rep_nodeOf v.1 (σ (rep v)))
  exact agree_trans h1 (agree_trans h2 h3)

theorem isChild_nu {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) {v u : Node k} :
    IsChild (nu σ v) (nu σ u) ↔ IsChild v u := by
  refine ⟨fun h => ?_, nu_child hσ⟩
  have := nu_child (inv_mem hσ) h
  rwa [nu_nu hσ, nu_nu hσ] at this

def phi (σ : Equiv.Perm (Leaf k)) (hσ : σ ∈ treeAut k) : DkGate k ≃ DkGate k :=
  Equiv.sumCongr (mmAct σ)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (nuEquiv σ hσ)))

theorem phi_inl (σ : Equiv.Perm (Leaf k)) (hσ : σ ∈ treeAut k) (x : MMVar (Leaf k)) :
    phi σ hσ (Sum.inl x) = Sum.inl (mmAct σ x) := rfl

theorem phi_inr (σ : Equiv.Perm (Leaf k)) (hσ : σ ∈ treeAut k) (i l : Leaf k) (v : Node k) :
    phi σ hσ (dkG i l v) = dkG i l (nu σ v) := rfl

theorem rep_nu_leaf {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) (v : Node k)
    (h : v.1.val = k) : rep (nu σ v) = σ (rep v) :=
  ((agree_k h _ _).1 (agree_rep_nodeOf v.1 (σ (rep v))))

theorem dk_wire (F : Type) [Field F] (g c : DkGate k) :
    (dk F k).wire g c = if c ∈ dkChildren k g then 1 else 0 := rfl

theorem phi_mem {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) (g c : DkGate k) :
    phi σ hσ c ∈ dkChildren k (phi σ hσ g) ↔ c ∈ dkChildren k g := by
  rcases g with x | ⟨i, l, v⟩
  · simp [phi_inl, dkChildren]
  · rcases c with ⟨⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨a, b, u⟩
    · have h1 : (Sum.inl (Sum.inl (a, b)) : DkGate k) = dkA a b := rfl
      have h2 : phi σ hσ (dkA a b) = dkA a (σ b) := rfl
      have h3 : (Sum.inr (i, l, v) : DkGate k) = dkG i l v := rfl
      have e : (nu σ v).1.val = v.1.val := rfl
      rw [h1, h2, h3, phi_inr, mem_A, mem_A, e]
      by_cases hk : v.1.val = k
      · rw [rep_nu_leaf hσ v hk]; simp [hk]
      · simp [hk]
    · have h1 : (Sum.inl (Sum.inr (a, b)) : DkGate k) = dkB a b := rfl
      have h2 : phi σ hσ (dkB a b) = dkB (σ a) b := rfl
      have h3 : (Sum.inr (i, l, v) : DkGate k) = dkG i l v := rfl
      have e : (nu σ v).1.val = v.1.val := rfl
      rw [h1, h2, h3, phi_inr, mem_B, mem_B, e]
      by_cases hk : v.1.val = k
      · rw [rep_nu_leaf hσ v hk]; simp [hk]
      · simp [hk]
    · have h3 : (Sum.inr (i, l, v) : DkGate k) = dkG i l v := rfl
      have h4 : (Sum.inr (a, b, u) : DkGate k) = dkG a b u := rfl
      rw [h4, h3, phi_inr, phi_inr, mem_G, mem_G, isChild_nu hσ]

theorem phi_extends (F : Type) [Field F] {σ : Equiv.Perm (Leaf k)} (hσ : σ ∈ treeAut k) :
    (dk F k).Extends (mmAct σ) (phi σ hσ) := by
  refine ⟨fun g c => ?_, fun g => ?_⟩
  · rw [dk_wire, dk_wire]
    exact if_congr (phi_mem hσ g c) rfl rfl
  · rcases g with x | ⟨i, l, ⟨d, w⟩⟩
    · rfl
    · show dkLabel F k (phi σ hσ (dkG i l ⟨d, w⟩)) =
        GateLabel.map (mmAct σ) (dkLabel F k (dkG i l ⟨d, w⟩))
      rw [phi_inr]
      by_cases h : d.val = k <;> simp [dkLabel, dkG, nu, nodeOf, h, GateLabel.map]


theorem child_ne (v : Node k) (h : v.1.val ≠ k) :
    Node.child v.1 v.2 h false ≠ Node.child v.1 v.2 h true := by
  intro hh
  have h1 := eq_of_heq (Sigma.mk.inj hh).2
  have h2 := congrFun h1 (Fin.last _)
  simp at h2

theorem below_of_child {v u : Node k} (hc : IsChild v u) {y : Leaf k} (hy : Below u y) :
    Below v y := by
  rw [isChild_iff] at hc
  rw [below_iff] at hy ⊢
  exact agree_trans (agree_mono (by omega) hy) hc.2

theorem exists_child_of_below {v : Node k} (h : v.1.val ≠ k) {y : Leaf k} (hy : Below v y) :
    ∃ u, IsChild v u ∧ Below u y := by
  have hlt : v.1.val + 1 < k + 1 := by have := v.1.isLt; omega
  refine ⟨nodeOf ⟨v.1.val + 1, hlt⟩ y, ?_, rfl⟩
  rw [isChild_iff]
  refine ⟨rfl, ?_⟩
  rw [below_iff] at hy
  exact agree_trans (agree_mono (by simp) (agree_rep_nodeOf ⟨v.1.val + 1, hlt⟩ y)) hy

theorem below_children (v : Node k) (h : v.1.val ≠ k) (y : Leaf k) :
    Below v y ↔ Below (Node.child v.1 v.2 h false) y ∨ Below (Node.child v.1 v.2 h true) y := by
  constructor
  · intro hy
    obtain ⟨u, ⟨h', b, rfl⟩, hu⟩ := exists_child_of_below h hy
    cases b
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (hy | hy)
    · exact below_of_child ⟨h, false, rfl⟩ hy
    · exact below_of_child ⟨h, true, rfl⟩ hy

theorem below_two_children {u u0 u1 : Node k} (h0 : IsChild u u0) (h1 : IsChild u u1)
    (hne : u0 ≠ u1) (y : Leaf k) : Below u y ↔ Below u0 y ∨ Below u1 y := by
  obtain ⟨h, b0, rfl⟩ := h0
  obtain ⟨h', b1, rfl⟩ := h1
  rw [below_children u h y]
  cases b0 <;> cases b1
  · exact absurd rfl hne
  · rfl
  · exact or_comm
  · exact absurd rfl hne

section ext
variable {F : Type} [Field F] {σ : Equiv.Perm (Leaf k)} {φ : DkGate k ≃ DkGate k}

theorem ext_inl (hφ : (dk F k).Extends (mmAct σ) φ) (x : MMVar (Leaf k)) :
    φ (Sum.inl x) = Sum.inl (mmAct σ x) := by
  have h := hφ.2 (Sum.inl x)
  change dkLabel F k (φ (Sum.inl x)) = GateLabel.map (mmAct σ) (dkLabel F k (Sum.inl x)) at h
  rcases hx : φ (Sum.inl x) with y | ⟨i, l, ⟨d, w⟩⟩
  · rw [hx] at h
    simp [dkLabel, GateLabel.map] at h
    rw [h]
  · rw [hx] at h
    by_cases hd : d.val = k <;> simp [dkLabel, GateLabel.map, hd] at h

theorem ext_inr (hφ : (dk F k).Extends (mmAct σ) φ) (i l : Leaf k) (v : Node k) :
    ∃ i' l' x, φ (dkG i l v) = dkG i' l' x := by
  have h := hφ.2 (dkG i l v)
  change dkLabel F k (φ (dkG i l v)) = GateLabel.map (mmAct σ) (dkLabel F k (dkG i l v)) at h
  rcases hx : φ (dkG i l v) with y | ⟨i', l', x⟩
  · rw [hx] at h
    obtain ⟨d, w⟩ := v
    by_cases hd : d.val = k <;> simp [dkLabel, dkG, GateLabel.map, hd] at h
  · exact ⟨i', l', x, rfl⟩

theorem ext_mem (hφ : (dk F k).Extends (mmAct σ) φ) (g c : DkGate k) :
    φ c ∈ dkChildren k (φ g) ↔ c ∈ dkChildren k g := by
  have := hφ.1 g c
  rw [dk_wire, dk_wire] at this
  by_cases h : c ∈ dkChildren k g
  · rw [if_pos h] at this
    have h2 : φ c ∈ dkChildren k (φ g) := by
      by_contra hc; rw [if_neg hc] at this; exact absurd this (by norm_num)
    exact ⟨fun _ => h, fun _ => h2⟩
  · rw [if_neg h] at this
    have h2 : φ c ∉ dkChildren k (φ g) := by
      intro hc; rw [if_pos hc] at this; exact absurd this (by norm_num)
    exact ⟨fun hh => absurd hh h2, fun hh => absurd hh h⟩

end ext


section claim
variable {F : Type} [Field F] {σ : Equiv.Perm (Leaf k)} {φ : DkGate k ≃ DkGate k}

theorem claim_leaf (hφ : (dk F k).Extends (mmAct σ) φ) (v : Node k) (hv : v.1.val = k) :
    ∃ u : Node k, u.1 = v.1 ∧ (∀ i l, φ (dkG i l v) = dkG i l u) ∧
      ∀ b, Below v b ↔ Below u (σ b) := by
  refine ⟨nodeOf v.1 (σ (rep v)), rfl, fun i l => ?_, fun b => ?_⟩
  · obtain ⟨i', l', x, hx⟩ := ext_inr hφ i l v
    have hA := (ext_mem hφ (dkG i l v) (dkA i (rep v))).2 ((mem_A _ _ _ _ _).2 ⟨hv, rfl, rfl⟩)
    have hB := (ext_mem hφ (dkG i l v) (dkB (rep v) l)).2 ((mem_B _ _ _ _ _).2 ⟨hv, rfl, rfl⟩)
    have e1 : φ (dkA i (rep v)) = dkA i (σ (rep v)) := ext_inl hφ _
    have e2 : φ (dkB (rep v) l) = dkB (σ (rep v)) l := ext_inl hφ _
    rw [e1, hx, mem_A] at hA
    rw [e2, hx, mem_B] at hB
    obtain ⟨hx1, rfl, hx3⟩ := hA
    obtain ⟨_, _, rfl⟩ := hB
    rw [hx]
    congr 1
    have : x.1 = v.1 := Fin.ext (by omega)
    rw [← nodeOf_rep x, ← hx3, this]
  · show Below v b ↔ nodeOf v.1 (σ b) = nodeOf v.1 (σ (rep v))
    rw [nodeOf_eq_iff, agree_k hv, below_iff, agree_k hv]
    exact ⟨fun h => by rw [h], fun h => σ.injective h⟩

theorem claim_step (hφ : (dk F k).Extends (mmAct σ) φ) (v : Node k) (h : v.1.val ≠ k)
    (ih : ∀ u : Node k, u.1.val = v.1.val + 1 →
      ∃ w : Node k, w.1 = u.1 ∧ (∀ i l, φ (dkG i l u) = dkG i l w) ∧
        ∀ b, Below u b ↔ Below w (σ b)) :
    ∃ u : Node k, u.1 = v.1 ∧ (∀ i l, φ (dkG i l v) = dkG i l u) ∧
      ∀ b, Below v b ↔ Below u (σ b) := by
  obtain ⟨u0, hu0d, hu0, hu0b⟩ := ih (Node.child v.1 v.2 h false) rfl
  obtain ⟨u1, hu1d, hu1, hu1b⟩ := ih (Node.child v.1 v.2 h true) rfl
  have key : ∀ i l : Leaf k, ∃ x, φ (dkG i l v) = dkG i l x ∧ IsChild x u0 ∧ IsChild x u1 := by
    intro i l
    obtain ⟨i', l', x, hx⟩ := ext_inr hφ i l v
    have c0 := (ext_mem hφ (dkG i l v) (dkG i l (Node.child v.1 v.2 h false))).2
      ((mem_G _ _ _ _ _ _).2 ⟨rfl, rfl, h, false, rfl⟩)
    have c1 := (ext_mem hφ (dkG i l v) (dkG i l (Node.child v.1 v.2 h true))).2
      ((mem_G _ _ _ _ _ _).2 ⟨rfl, rfl, h, true, rfl⟩)
    rw [hu0, hx, mem_G] at c0
    rw [hu1, hx, mem_G] at c1
    obtain ⟨rfl, rfl, c0⟩ := c0
    obtain ⟨_, _, c1⟩ := c1
    exact ⟨x, hx, c0, c1⟩
  set u : Node k := nodeOf v.1 (rep u0) with hu
  have hx : ∀ i l, ∃ x, φ (dkG i l v) = dkG i l x ∧ x = u := by
    intro i l
    obtain ⟨x, hx, c0, -⟩ := key i l
    refine ⟨x, hx, ?_⟩
    rw [isChild_iff] at c0
    have hxd : x.1 = v.1 := Fin.ext (by
      have : u0.1 = (Node.child v.1 v.2 h false).1 := hu0d
      have h3 : u0.1.val = v.1.val + 1 := by rw [this]; rfl
      omega)
    have e : nodeOf x.1 (rep x) = nodeOf x.1 (rep u0) := (nodeOf_eq_iff _ _ _).2 (agree_symm c0.2)
    show x = nodeOf v.1 (rep u0)
    calc x = nodeOf x.1 (rep x) := (nodeOf_rep x).symm
      _ = nodeOf x.1 (rep u0) := e
      _ = nodeOf v.1 (rep u0) := by rw [hxd]
  have hφu : ∀ i l, φ (dkG i l v) = dkG i l u := by
    intro i l
    obtain ⟨x, hx1, hx2⟩ := hx i l
    rw [hx1, hx2]
  refine ⟨u, rfl, hφu, fun b => ?_⟩
  obtain ⟨x, hx1, c0, c1⟩ := key (fun _ => false) (fun _ => false)
  have hxu : x = u := (hx _ _).elim fun x' hx' => by
    have e : x = x' := by
      have := hx1.symm.trans hx'.1
      simpa [dkG] using this
    rw [e]; exact hx'.2
  subst hxu
  have hne : u0 ≠ u1 := by
    intro heq
    have h1 := (hu1b (rep (Node.child v.1 v.2 h true))).1 (below_rep _)
    rw [← heq] at h1
    have h2 := (hu0b _).2 h1
    exact child_ne v h (h2.symm.trans (below_rep (Node.child v.1 v.2 h true)))
  rw [below_children v h, hu0b, hu1b, below_two_children c0 c1 hne]

end claim


section final
variable {F : Type} [Field F] {σ : Equiv.Perm (Leaf k)} {φ : DkGate k ≃ DkGate k}

theorem claim_all (hφ : (dk F k).Extends (mmAct σ) φ) (v : Node k) :
    ∃ u : Node k, u.1 = v.1 ∧ (∀ i l, φ (dkG i l v) = dkG i l u) ∧
      ∀ b, Below v b ↔ Below u (σ b) := by
  have : ∀ m, ∀ v : Node k, v.1.val + m = k → ∃ u : Node k, u.1 = v.1 ∧
      (∀ i l, φ (dkG i l v) = dkG i l u) ∧ ∀ b, Below v b ↔ Below u (σ b) := by
    intro m
    induction m with
    | zero => intro v hv; exact claim_leaf hφ v (by omega)
    | succ m ih => intro v hv; exact claim_step hφ v (by omega) (fun u hu => ih u (by omega))
  exact this (k - v.1.val) v (by have := v.1.isLt; omega)

theorem mem_treeAut_of (hφ : (dk F k).Extends (mmAct σ) φ) : σ ∈ treeAut k := by
  intro i b b'
  obtain ⟨u, hud, -, hb⟩ := claim_all hφ (nodeOf i b)
  have h2 : Below u (σ b) := (hb b).1 rfl
  have hud' : u.1 = i := hud
  have e0 : AgreeUpTo i b b' ↔ Below (nodeOf i b) b' := by
    show _ ↔ nodeOf i b' = nodeOf i b
    rw [nodeOf_eq_iff]; exact ⟨agree_symm, agree_symm⟩
  have e : Below u (σ b') ↔ nodeOf u.1 (σ b') = nodeOf u.1 (σ b) := by
    unfold Below at h2 ⊢; rw [h2]
  rw [e0, hb b', e, hud', nodeOf_eq_iff]
  exact ⟨agree_symm, agree_symm⟩

theorem out_fixed (hφ : (dk F k).Extends (mmAct σ) φ) (a b : Leaf k) :
    φ (dkOut k (a, b)) = dkOut k (a, b) := by
  obtain ⟨u, hud, hu, -⟩ := claim_all hφ (⟨⟨0, Nat.succ_pos k⟩, Fin.elim0⟩ : Node k)
  show φ (dkG a b _) = dkG a b _
  rw [hu]
  congr 1
  obtain ⟨⟨e, he⟩, w⟩ := u
  have : e = 0 := congrArg Fin.val hud
  subst this
  congr 1
  exact Subsingleton.elim _ _

end final

instance (v : Node k) (b : Leaf k) : Decidable (Below v b) :=
  inferInstanceAs (Decidable (nodeOf v.1 b = v))

section val
variable {F : Type} [Field F]

theorem val_inl (x : MMVar (Leaf k)) : (dk F k).val (Sum.inl x) = MvPolynomial.X x := by
  rw [Circuit.val_eq]; rfl

theorem children_leaf (v : Node k) (hv : v.1.val = k) (i l : Leaf k) :
    dkChildren k (dkG i l v) = {dkA i (rep v), dkB (rep v) l} := by
  obtain ⟨d, w⟩ := v
  have hr := rep_leaf ⟨d, w⟩ hv
  simp only at hr hv
  simp [dkChildren, dkG, hv, hr, dkA, dkB]

theorem children_int (v : Node k) (hv : v.1.val ≠ k) (i l : Leaf k) :
    dkChildren k (dkG i l v) =
      {dkG i l (Node.child v.1 v.2 hv false), dkG i l (Node.child v.1 v.2 hv true)} := by
  obtain ⟨d, w⟩ := v
  simp only at hv
  simp [dkChildren, dkG, hv]

theorem label_leaf (v : Node k) (hv : v.1.val = k) (i l : Leaf k) :
    (dk F k).label (dkG i l v) = GateLabel.mul := by
  obtain ⟨d, w⟩ := v
  simp only at hv
  simp [dk, dkLabel, dkG, hv]

theorem label_int (v : Node k) (hv : v.1.val ≠ k) (i l : Leaf k) :
    (dk F k).label (dkG i l v) = GateLabel.add := by
  obtain ⟨d, w⟩ := v
  simp only at hv
  simp [dk, dkLabel, dkG, hv]

theorem val_leaf (v : Node k) (hv : v.1.val = k) (i l : Leaf k) :
    (dk F k).val (dkG i l v) = MvPolynomial.X (Sum.inl (i, rep v)) *
      MvPolynomial.X (Sum.inr (rep v, l)) := by
  rw [Circuit.val_eq, label_leaf v hv]
  have : ∀ c, (dk F k).val c ^ (dk F k).wire (dkG i l v) c =
      if c ∈ dkChildren k (dkG i l v) then (dk F k).val c else 1 := by
    intro c; rw [dk_wire]; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, children_leaf v hv,
    Finset.prod_pair (by simp [dkA, dkB])]
  rw [dkA, dkB, val_inl, val_inl]

theorem val_int (v : Node k) (hv : v.1.val ≠ k) (i l : Leaf k) :
    (dk F k).val (dkG i l v) = (dk F k).val (dkG i l (Node.child v.1 v.2 hv false)) +
      (dk F k).val (dkG i l (Node.child v.1 v.2 hv true)) := by
  rw [Circuit.val_eq, label_int v hv]
  have : ∀ c, (((dk F k).wire (dkG i l v) c : ℕ) : MvPolynomial (MMVar (Leaf k)) F) *
      (dk F k).val c = if c ∈ dkChildren k (dkG i l v) then (dk F k).val c else 0 := by
    intro c; rw [dk_wire]; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, children_int v hv,
    Finset.sum_pair]
  simp [dkG, child_ne]

theorem val_formula (m : ℕ) : ∀ v : Node k, v.1.val + m = k → ∀ i l : Leaf k,
    (dk F k).val (dkG i l v) = ∑ j, if Below v j then
      (MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, l)) :
        MvPolynomial (MMVar (Leaf k)) F) else 0 := by
  induction m with
  | zero =>
    intro v hv i l
    have hv' : v.1.val = k := by omega
    rw [val_leaf v hv']
    have : ∀ j, Below v j ↔ rep v = j := fun j => by
      rw [below_iff, agree_k hv']; exact ⟨fun h => h.symm, fun h => h.symm⟩
    simp only [this]
    rw [Finset.sum_ite_eq]; simp
  | succ m ih =>
    intro v hv i l
    have hv' : v.1.val ≠ k := by omega
    rw [val_int v hv', ih _ (by show v.1.val + 1 + m = k; omega),
      ih _ (by show v.1.val + 1 + m = k; omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdis : ¬ (Below (Node.child v.1 v.2 hv' false) j ∧
        Below (Node.child v.1 v.2 hv' true) j) := by
      rintro ⟨h0, h1⟩
      exact child_ne v hv' (h0.symm.trans h1)
    have hb := below_children v hv' j
    by_cases h0 : Below (Node.child v.1 v.2 hv' false) j
    · have h1 : ¬ Below (Node.child v.1 v.2 hv' true) j := fun h1 => hdis ⟨h0, h1⟩
      have : Below v j := hb.2 (Or.inl h0)
      simp [h0, h1, this]
    · by_cases h1 : Below (Node.child v.1 v.2 hv' true) j
      · have : Below v j := hb.2 (Or.inr h1)
        simp [h0, h1, this]
      · have : ¬ Below v j := fun h => by
          rcases hb.1 h with h | h
          · exact h0 h
          · exact h1 h
        simp [h0, h1, this]

theorem computes : (dk F k).ComputesMMAt (dkOut k) := by
  intro a b
  show (dk F k).val (dkG a b (⟨⟨0, Nat.succ_pos k⟩, Fin.elim0⟩ : Node k)) = _
  rw [val_formula (k - 0) _ (by simp) a b, mmEntry]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos]
  rw [below_iff]
  intro t ht
  simp at ht

end val


section size
variable {F : Type} [Field F]

theorem sum_wire (g : DkGate k) : ∑ c, (dk F k).wire g c = (dkChildren k g).card := by
  simp only [dk_wire]
  rw [Finset.sum_boole]
  simp

theorem card_children (i l : Leaf k) (v : Node k) : (dkChildren k (dkG i l v)).card = 2 := by
  by_cases hv : v.1.val = k
  · rw [children_leaf v hv, Finset.card_pair]
    simp [dkA, dkB]
  · rw [children_int v hv, Finset.card_pair]
    simp [dkG, child_ne]

theorem card_leaf : Fintype.card (Leaf k) = 2 ^ k := by
  simp [Leaf, Fintype.card_fun]

theorem geom (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem card_node : Fintype.card (Node k) + 1 = 2 ^ (k + 1) := by
  unfold Node
  rw [Fintype.card_sigma]
  have : ∀ d : Fin (k + 1), Fintype.card (Fin d → Bool) = 2 ^ d.val := fun d => by
    simp [Fintype.card_fun]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun d => 2 ^ d) (k + 1)]
  exact geom (k + 1)

theorem size_eq : (dk F k).size = 4 * (2 ^ k) ^ 3 - 2 * (2 ^ k) ^ 2 := by
  unfold Circuit.size
  simp only [sum_wire]
  rw [Fintype.sum_sum_type]
  have h1 : ∑ x : MMVar (Leaf k), (dkChildren k (Sum.inl x)).card = 0 := by
    simp [dkChildren]
  have h2 : ∑ x : Leaf k × Leaf k × Node k, (dkChildren k (Sum.inr x)).card =
      Fintype.card (Leaf k × Leaf k × Node k) * 2 := by
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x _ => card_children x.1 x.2.1 x.2.2
  rw [h1, h2, zero_add]
  simp only [Fintype.card_prod, card_leaf]
  have hn := card_node (k := k)
  have hN : 0 < 2 ^ k := Nat.two_pow_pos k
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ k = M + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [pow_succ, hM] at hn
  rw [hM]
  have hc : Fintype.card (Node k) = 2 * M + 1 := by omega
  rw [hc]
  symm
  apply Nat.sub_eq_of_eq_add
  ring

end size

end SymCircMM.Dev.T214

namespace SymCircMM

theorem chk_theorem_2_14_dk_symmetry_group (F : Type) [Field F] (k : ℕ) :
    (∀ σ : Equiv.Perm (Leaf k), (∃ φ, (dk F k).Extends (mmAct σ) φ) ↔ σ ∈ treeAut k) ∧
    (dk F k).ComputesMMAt (dkOut k) ∧
    (dk F k).size = 4 * (2 ^ k) ^ 3 - 2 * (2 ^ k) ^ 2 ∧
    (∀ G : Subgroup (Equiv.Perm (Leaf k)), (dk F k).IsGSymmetric G ↔ G ≤ treeAut k) ∧
    (∀ σ ∈ treeAut k, ∀ φ, (dk F k).Extends (mmAct σ) φ →
        ∀ a b, φ (dkOut k (a, b)) = dkOut k (a, b)) ∧
    (dk F k).IsGSymmetricStrict (treeAut k) (dkOut k) := by
  have h1 : ∀ σ : Equiv.Perm (Leaf k), (∃ φ, (dk F k).Extends (mmAct σ) φ) ↔ σ ∈ treeAut k :=
    fun σ => ⟨fun ⟨_, hφ⟩ => Dev.T214.mem_treeAut_of hφ,
      fun hσ => ⟨_, Dev.T214.phi_extends F hσ⟩⟩
  refine ⟨h1, Dev.T214.computes, Dev.T214.size_eq, fun G => ?_,
    fun σ _ φ hφ a b => Dev.T214.out_fixed hφ a b, ?_, fun σ hσ => ?_⟩
  · exact ⟨fun h σ hσ => (h1 σ).1 (h σ hσ), fun h σ hσ => (h1 σ).2 (h hσ)⟩
  · intro g g' hg hgg'
    rcases g with x | ⟨i, l, ⟨d, w⟩⟩
    · rcases g' with y | ⟨i', l', ⟨d', w'⟩⟩
      · simpa [dk, dkLabel] using hgg'
      · by_cases hd : d'.val = k <;> simp [dk, dkLabel, hd] at hgg'
    · by_cases hd : d.val = k <;> simp [dk, dkLabel, GateLabel.isLeaf, hd] at hg
  · obtain ⟨φ, hφ⟩ := (h1 σ).2 hσ
    exact ⟨φ, hφ, fun p => Dev.T214.out_fixed hφ p.1 p.2⟩

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_theorem_2_14_dk_symmetry_group := @SymCircMM.chk_theorem_2_14_dk_symmetry_group
