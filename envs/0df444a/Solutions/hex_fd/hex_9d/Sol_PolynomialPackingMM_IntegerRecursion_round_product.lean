-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.round_product
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:13:20.567552+00:00
-- url     : https://prove2.me/submissions/3bbff14a-7628-47d7-ac91-ead93d98cc91

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_fd9d796e

abbrev Tri := Finset ℤ × Finset ℤ × Finset ℤ

noncomputable def negT (s : Finset ℤ) : Finset ℤ := s.image (fun z => -z)

lemma negT_negT (s : Finset ℤ) : negT (negT s) = s := by
  unfold negT
  rw [Finset.image_image]
  simp

noncomputable def box (n : ℕ) (F : Fin n → Tri) : Shape :=
  ⟨n, Fintype.piFinset (fun k => (F k).1), Fintype.piFinset (fun k => (F k).2.1),
    Fintype.piFinset (fun k => (F k).2.2)⟩

lemma tensorSupport_pi {m n : ℕ} (F : Fin m → Finset ℤ) (G : Fin n → Finset ℤ) :
    tensorSupport (Fintype.piFinset F) (Fintype.piFinset G) =
      Fintype.piFinset (Fin.append F G) := by
  ext w
  simp only [tensorSupport, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
    Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩ k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [appendExponent, hu i]
    · simp [appendExponent, hv j]
  · intro hw
    refine ⟨fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j),
      ⟨fun i => ?_, fun j => ?_⟩, ?_⟩
    · have := hw (Fin.castAdd n i); simpa using this
    · have := hw (Fin.natAdd m j); simpa using this
    · exact Fin.append_castAdd_natAdd

lemma neg_pi {n : ℕ} (F : Fin n → Finset ℤ) :
    negativeSupport (Fintype.piFinset F) = Fintype.piFinset (fun k => negT (F k)) := by
  ext w
  simp only [negativeSupport, negT, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨e, he, rfl⟩ k
    exact ⟨e k, he k, rfl⟩
  · intro hw
    refine ⟨-w, fun k => ?_, neg_neg w⟩
    obtain ⟨z, hz, hzw⟩ := hw k
    simp only [Pi.neg_apply, ← hzw, neg_neg]; exact hz

lemma box_tensor {m n : ℕ} (F : Fin m → Tri) (G : Fin n → Tri) :
    (box m F).tensor (box n G) = box (m + n) (Fin.append F G) := by
  simp only [box, Shape.tensor, tensorSupport_pi, Shape.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> funext k <;>
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

noncomputable def rolesT (t : Tri) : Fin 3 → Finset ℤ := ![t.1, t.2.1, negT t.2.2]

noncomputable def exT (σ : Equiv.Perm (Fin 3)) (t : Tri) : Tri :=
  (rolesT t (σ.symm 0), rolesT t (σ.symm 1), negT (rolesT t (σ.symm 2)))

lemma box_roles {n : ℕ} (F : Fin n → Tri) (i : Fin 3) :
    (box n F).roles i = Fintype.piFinset (fun k => rolesT (F k) i) := by
  fin_cases i
  · rfl
  · rfl
  · show negativeSupport (Fintype.piFinset (fun k => (F k).2.2)) = _
    rw [neg_pi]; rfl

lemma box_exchange {n : ℕ} (F : Fin n → Tri) (σ : Equiv.Perm (Fin 3)) :
    (box n F).exchange σ = box n (fun k => exT σ (F k)) := by
  show (⟨n, (box n F).roles (σ.symm 0), (box n F).roles (σ.symm 1),
    negativeSupport ((box n F).roles (σ.symm 2))⟩ : Shape) = box n _
  rw [box_roles, box_roles, box_roles, neg_pi]
  rfl

def pn (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => pn m d + m

noncomputable def powF {m : ℕ} (F : Fin m → Tri) : (d : ℕ) → Fin (pn m d) → Tri
  | 0 => fun k => Fin.elim0 k
  | d + 1 => Fin.append (powF F d) F

lemma unit_eq_box (G : Fin 0 → Tri) : unitShape = box 0 G := by
  simp only [unitShape, box, Shape.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> ext w <;> simp only [Finset.mem_singleton, Fintype.mem_piFinset] <;>
    exact ⟨fun _ k => k.elim0, fun _ => Subsingleton.elim _ _⟩

lemma box_power {m : ℕ} (F : Fin m → Tri) : ∀ d, (box m F).power d = box (pn m d) (powF F d)
  | 0 => unit_eq_box _
  | d + 1 => by
    show ((box m F).power d).tensor (box m F) = box (pn m d + m) (Fin.append (powF F d) F)
    rw [box_power F d, box_tensor]

noncomputable def ivl (n : ℕ) : Finset ℤ := (Finset.range n).image (fun i : ℕ => (i : ℤ))

noncomputable def tF (a b : ℕ) : Tri := (ivl a, ivl b, ivl (a + b - 1))

lemma img_fin1 (n : ℕ) : (Finset.range n).image (fun (i : ℕ) (_ : Fin 1) => (i : ℤ)) =
    Fintype.piFinset (fun _ : Fin 1 => ivl n) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_range, Fintype.mem_piFinset, ivl]
  constructor
  · rintro ⟨i, hi, rfl⟩ k; exact ⟨i, hi, rfl⟩
  · intro hw
    obtain ⟨i, hi, hiw⟩ := hw 0
    refine ⟨i, hi, ?_⟩
    funext k
    rw [Fin.fin_one_eq_zero k, hiw]

lemma full_eq_box (a b : ℕ) : full a b = box 1 (fun _ => tF a b) := by
  simp only [full, box, tF, img_fin1]

noncomputable def Qf (a b : ℕ) : Fin (1 + 1) → Tri :=
  Fin.append (fun _ : Fin 1 => tF a b) (fun _ : Fin 1 => exT swap23 (tF a b))

noncomputable def Pf (d a b : ℕ) : Fin (pn (1 + 1) d) → Tri := powF (Qf a b) d

noncomputable def Ff (d a b : ℕ) : Fin ((pn (1 + 1) d + pn (1 + 1) d) + pn (1 + 1) d) → Tri :=
  Fin.append (Fin.append (Pf d a b) (fun k => exT swap12 (Pf d a b k)))
    (fun k => exT swap13 (Pf d a b k))

lemma round_eq_box (d a b : ℕ) : roundShape d a b = box _ (Ff d a b) := by
  have hmid : mid a b = box 1 (fun _ => exT swap23 (tF a b)) := by
    rw [mid, full_eq_box, box_exchange]
  have hbal : balanced d a b = box (pn (1 + 1) d) (Pf d a b) := by
    rw [balanced, full_eq_box, hmid, box_tensor, box_power]; rfl
  rw [roundShape, hbal, box_exchange, box_exchange, box_tensor, box_tensor]
  rfl

lemma exT12 (l r o : Finset ℤ) : exT swap12 (l, r, o) = (r, l, o) := by
  have h0 : swap12.symm 0 = 1 := by decide
  have h1 : swap12.symm 1 = 0 := by decide
  have h2 : swap12.symm 2 = 2 := by decide
  simp [exT, h0, h1, h2, rolesT, negT_negT]

lemma exT13 (l r o : Finset ℤ) : exT swap13 (l, r, o) = (negT o, r, negT l) := by
  have h0 : swap13.symm 0 = 2 := by decide
  have h1 : swap13.symm 1 = 1 := by decide
  have h2 : swap13.symm 2 = 0 := by decide
  simp [exT, h0, h1, h2, rolesT]

lemma exT23 (l r o : Finset ℤ) : exT swap23 (l, r, o) = (l, negT o, negT r) := by
  have h0 : swap23.symm 0 = 0 := by decide
  have h1 : swap23.symm 1 = 2 := by decide
  have h2 : swap23.symm 2 = 1 := by decide
  simp [exT, h0, h1, h2, rolesT]

lemma sum_append {m n : ℕ} (A : Fin m → Tri) (B : Fin n → Tri) (H : Tri → ℕ) :
    ∑ j, H (Fin.append A B j) = ∑ i, H (A i) + ∑ i, H (B i) := by
  rw [Fin.sum_univ_add]; simp

lemma sum_powF {m : ℕ} (Q : Fin m → Tri) (H : Tri → ℕ) :
    ∀ d, ∑ j, H (powF Q d j) = d * ∑ i, H (Q i)
  | 0 => by show ∑ j : Fin 0, H (powF Q 0 j) = 0 * _; simp
  | d + 1 => by
    show ∑ j, H (Fin.append (powF Q d) Q j) = (d + 1) * ∑ i, H (Q i)
    rw [sum_append, sum_powF Q H d]; ring

lemma sum_Qf (a b : ℕ) (H : Tri → ℕ) :
    ∑ i, H (Qf a b i) = H (tF a b) + H (exT swap23 (tF a b)) := by
  unfold Qf
  rw [sum_append]
  simp

lemma sum_Ff (d a b : ℕ) (H : Tri → ℕ) :
    ∑ j, H (Ff d a b j) = d * (H (tF a b) + H (exT swap23 (tF a b))) +
      d * (H (exT swap12 (tF a b)) + H (exT swap12 (exT swap23 (tF a b)))) +
      d * (H (exT swap13 (tF a b)) + H (exT swap13 (exT swap23 (tF a b)))) := by
  simp only [Ff, sum_append, Pf]
  have e1 := sum_powF (Qf a b) H d
  have e2 := sum_powF (Qf a b) (fun t => H (exT swap12 t)) d
  have e3 := sum_powF (Qf a b) (fun t => H (exT swap13 t)) d
  rw [e1, e2, e3, sum_Qf, sum_Qf (H := fun t => H (exT swap12 t)),
    sum_Qf (H := fun t => H (exT swap13 t))]

lemma sum_Ff_eq (d a b : ℕ) (H : Tri → ℕ) : ∑ j, H (Ff d a b j) = ∑ j, H (Ff d b a j) := by
  rw [sum_Ff, sum_Ff]
  simp only [tF, exT12, exT13, exT23, negT_negT, Nat.add_comm b a]
  ring

lemma cnt_eq (d a b : ℕ) (c : Tri) :
    (Finset.univ.filter (fun j => Ff d a b j = c)).card =
      (Finset.univ.filter (fun j => Ff d b a j = c)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_Ff_eq d a b (fun t => if t = c then 1 else 0)

lemma exists_perm {N : ℕ} (F G : Fin N → Tri)
    (h : ∀ c, (Finset.univ.filter (fun j => F j = c)).card =
      (Finset.univ.filter (fun j => G j = c)).card) :
    ∃ π : Fin N ≃ Fin N, ∀ j, G (π j) = F j := by
  have e : ∀ c, {j // F j = c} ≃ {j // G j = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h c])
  exact ⟨Equiv.ofFiberEquiv e, fun j => Equiv.ofFiberEquiv_map e j⟩

lemma rename_pi {n : ℕ} (π : Fin n ≃ Fin n) (H : Fin n → Finset ℤ) :
    renameSupport π (Fintype.piFinset H) = Fintype.piFinset (fun j => H (π.symm j)) := by
  ext w
  simp only [renameSupport, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨u, hu, rfl⟩ j; exact hu _
  · intro hw
    refine ⟨fun i => w (π i), fun i => ?_, ?_⟩
    · have := hw (π i); simpa using this
    · funext j; simp

lemma box_iso {N : ℕ} (F G : Fin N → Tri) (π : Fin N ≃ Fin N) (h : ∀ j, G (π j) = F j) :
    (box N F).Isomorphic (box N G) := by
  have hG : ∀ j, G j = F (π.symm j) := fun j => by rw [← h (π.symm j), Equiv.apply_symm_apply]
  refine ⟨π, ?_, ?_, ?_⟩
  · show Fintype.piFinset (fun k => (G k).1) =
      renameSupport π (Fintype.piFinset (fun k => (F k).1))
    rw [rename_pi]; simp only [hG]
  · show Fintype.piFinset (fun k => (G k).2.1) =
      renameSupport π (Fintype.piFinset (fun k => (F k).2.1))
    rw [rename_pi]; simp only [hG]
  · show Fintype.piFinset (fun k => (G k).2.2) =
      renameSupport π (Fintype.piFinset (fun k => (F k).2.2))
    rw [rename_pi]; simp only [hG]

theorem part_iso (d a b : ℕ) : (roundShape d a b).Isomorphic (roundShape d b a) := by
  rw [round_eq_box, round_eq_box]
  obtain ⟨π, hπ⟩ := exists_perm _ _ (cnt_eq d a b)
  exact box_iso _ _ π hπ

noncomputable def rlZ (s : Finset ℤ) : ℕ :=
  if h : s.Nonempty then (s.max' h - s.min' h + 1).toNat else 0

lemma rangeLength_pi {n : ℕ} (H : Fin n → Finset ℤ) (hH : ∀ j, (H j).Nonempty) (k : Fin n) :
    rangeLength (Fintype.piFinset H) k = rlZ (H k) := by
  have hne : (Fintype.piFinset H).Nonempty := Fintype.piFinset_nonempty.mpr hH
  have himg : (Fintype.piFinset H).image (fun e => e k) = H k :=
    Fintype.eval_image_piFinset H k (fun b _ => hH b)
  unfold rangeLength rlZ
  rw [dif_pos hne, dif_pos (hH k)]
  simp only [himg]

lemma max'_eq {s : Finset ℤ} (h : s.Nonempty) {m : ℤ} (hm : m ∈ s) (hle : ∀ x ∈ s, x ≤ m) :
    s.max' h = m :=
  le_antisymm (Finset.max'_le s h m hle) (Finset.le_max' s m hm)

lemma min'_eq {s : Finset ℤ} (h : s.Nonempty) {m : ℤ} (hm : m ∈ s) (hle : ∀ x ∈ s, m ≤ x) :
    s.min' h = m :=
  le_antisymm (Finset.min'_le s m hm) (Finset.le_min' s h m hle)

lemma ivl_nonempty {n : ℕ} (hn : 1 ≤ n) : (ivl n).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩⟩

lemma mem_ivl {n : ℕ} {x : ℤ} : x ∈ ivl n ↔ 0 ≤ x ∧ x < n := by
  simp only [ivl, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨by positivity, by exact_mod_cast hi⟩
  · rintro ⟨h0, h1⟩; exact ⟨x.toNat, by omega, by omega⟩

lemma rlZ_ivl {n : ℕ} (hn : 1 ≤ n) : rlZ (ivl n) = n := by
  unfold rlZ
  rw [dif_pos (ivl_nonempty hn)]
  rw [max'_eq (ivl_nonempty hn) (m := (n : ℤ) - 1) (mem_ivl.mpr ⟨by omega, by omega⟩)
      (fun x hx => by have := mem_ivl.mp hx; omega),
    min'_eq (ivl_nonempty hn) (m := 0) (mem_ivl.mpr ⟨le_refl _, by omega⟩)
      (fun x hx => (mem_ivl.mp hx).1)]
  omega

lemma negT_nonempty {s : Finset ℤ} (h : s.Nonempty) : (negT s).Nonempty := h.image _

lemma rlZ_negT (s : Finset ℤ) : rlZ (negT s) = rlZ s := by
  unfold rlZ
  by_cases h : s.Nonempty
  · rw [dif_pos (negT_nonempty h), dif_pos h]
    have hmax : (negT s).max' (negT_nonempty h) = -(s.min' h) := by
      apply max'_eq
      · exact Finset.mem_image_of_mem _ (Finset.min'_mem s h)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have := Finset.min'_le s y hy; linarith
    have hmin : (negT s).min' (negT_nonempty h) = -(s.max' h) := by
      apply min'_eq
      · exact Finset.mem_image_of_mem _ (Finset.max'_mem s h)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have := Finset.le_max' s y hy; linarith
    rw [hmax, hmin]
    congr 1; ring
  · have h' : ¬ (negT s).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx
      exact h ⟨y, hy⟩
    rw [dif_neg h', dif_neg h]

def goodT (a b : ℕ) (t : Tri) : Prop :=
  t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
  min (rlZ t.1 + rlZ t.2.1 - 1) (min (rlZ t.1 + rlZ t.2.2 - 1) (rlZ t.2.1 + rlZ t.2.2 - 1)) =
    a + b - 1

lemma effort_box {N : ℕ} (a b : ℕ) (F : Fin N → Tri) (hF : ∀ k, goodT a b (F k)) :
    (box N F).effort = (a + b - 1) ^ N := by
  have h1 : ∀ k, (F k).1.Nonempty := fun k => (hF k).1
  have h2 : ∀ k, (F k).2.1.Nonempty := fun k => (hF k).2.1
  have h3 : ∀ k, (F k).2.2.Nonempty := fun k => (hF k).2.2.1
  unfold Shape.effort
  rw [if_pos (show (box N F).left.Nonempty ∧ (box N F).right.Nonempty ∧
      (box N F).output.Nonempty from ⟨Fintype.piFinset_nonempty.mpr h1,
        Fintype.piFinset_nonempty.mpr h2, Fintype.piFinset_nonempty.mpr h3⟩)]
  dsimp only [box]
  simp only [rangeLength_pi _ h1, rangeLength_pi _ h2, rangeLength_pi _ h3]
  rw [Finset.prod_congr rfl (fun k _ => (hF k).2.2.2), Finset.prod_const]
  congr 1
  exact Finset.card_fin N

lemma all_append (p : Tri → Prop) {m n : ℕ} (A : Fin m → Tri) (B : Fin n → Tri)
    (hA : ∀ i, p (A i)) (hB : ∀ i, p (B i)) : ∀ j, p (Fin.append A B j) := by
  intro j
  refine Fin.addCases (motive := fun j => p (Fin.append A B j)) (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact hA i
  · rw [Fin.append_right]; exact hB i

lemma all_powF (p : Tri → Prop) {m : ℕ} (Q : Fin m → Tri) (hQ : ∀ i, p (Q i)) :
    ∀ d j, p (powF Q d j)
  | 0, j => Fin.elim0 j
  | d + 1, j => all_append p (powF Q d) Q (all_powF p Q hQ d) hQ j

lemma all_Ff (p : Tri → Prop) (d a b : ℕ) (h1 : p (tF a b)) (h2 : p (exT swap23 (tF a b)))
    (h3 : p (exT swap12 (tF a b))) (h4 : p (exT swap12 (exT swap23 (tF a b))))
    (h5 : p (exT swap13 (tF a b))) (h6 : p (exT swap13 (exT swap23 (tF a b)))) :
    ∀ j, p (Ff d a b j) := by
  have hQ : ∀ (g : Tri → Tri), p (g (tF a b)) → p (g (exT swap23 (tF a b))) →
      ∀ i, p (g (Qf a b i)) := by
    intro g hg1 hg2
    exact all_append (fun t => p (g t)) _ _ (fun _ => hg1) (fun _ => hg2)
  unfold Ff Pf
  apply all_append
  · apply all_append
    · exact all_powF p _ (hQ id h1 h2) d
    · exact all_powF (fun t => p (exT swap12 t)) _ (hQ (exT swap12) h3 h4) d
  · exact all_powF (fun t => p (exT swap13 t)) _ (hQ (exT swap13) h5 h6) d

lemma pn_eq (m : ℕ) : ∀ d, pn m d = m * d
  | 0 => rfl
  | d + 1 => by show pn m d + m = m * (d + 1); rw [pn_eq m d]; ring

lemma goodT_mk (a b : ℕ) (l r o : Finset ℤ) (hl : l.Nonempty) (hr : r.Nonempty)
    (ho : o.Nonempty)
    (h : min (rlZ l + rlZ r - 1) (min (rlZ l + rlZ o - 1) (rlZ r + rlZ o - 1)) = a + b - 1) :
    goodT a b (l, r, o) := ⟨hl, hr, ho, h⟩

theorem part_effort (d a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (roundShape d a b).effort = (a + b - 1) ^ (6 * d) := by
  have hab : 1 ≤ a + b - 1 := by omega
  have nI := ivl_nonempty ha
  have nJ := ivl_nonempty hb
  have nK := ivl_nonempty hab
  rw [round_eq_box, effort_box a b]
  · congr 1; rw [pn_eq]; ring
  · apply all_Ff <;> simp only [tF, exT12, exT13, exT23, negT_negT] <;>
      refine goodT_mk _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      first
      | assumption
      | exact negT_nonempty ‹_›
      | (simp only [rlZ_negT, rlZ_ivl ha, rlZ_ivl hb, rlZ_ivl hab]; omega)

theorem part_ordinary (d : ℕ) (p q r : ℕ+) :
    IsOrdinaryMatrixProduct (product (roundShape d 1 1) p q r) := by
  have hivl : ivl 1 = {0} := by simp [ivl]
  have hneg : negT {0} = {0} := by simp [negT]
  have ht : tF 1 1 = ({0}, {0}, {0}) := by simp [tF, hivl]
  have hz : ∀ j, Ff d 1 1 j = ({0}, {0}, {0}) := by
    apply all_Ff (fun t => t = ({0}, {0}, {0})) <;> simp [ht, exT12, exT13, exT23, hneg]
  unfold IsOrdinaryMatrixProduct product
  rw [round_eq_box]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [box, hz] <;> exact Fintype.piFinset_singleton 0

end P2M_fd9d796e

open P2M_fd9d796e

theorem solution :
  ∀ (d a b : ℕ+),
  (roundShape d a b).Isomorphic (roundShape d b a) ∧
    (roundShape d a b).effort = ((a : ℕ) + b - 1) ^ (6 * (d : ℕ)) ∧
    ∀ p q r : ℕ+, IsOrdinaryMatrixProduct (product (roundShape d 1 1) p q r) := by
  intro d a b
  exact ⟨part_iso d a b, part_effort d a b a.pos b.pos, fun p q r => part_ordinary d p q r⟩
