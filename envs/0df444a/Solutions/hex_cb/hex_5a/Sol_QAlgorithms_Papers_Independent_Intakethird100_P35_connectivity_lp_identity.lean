-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P35.connectivity_lp_identity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:41.566224+00:00
-- url     : https://prove2.me/submissions/1b95d2d0-43d3-48cc-97d6-078693cec84b

import Definitions.hex_55.hex_c8.Def_QAlgorithms_Papers_Independent_Intakethird100_P35

noncomputable section

open scoped BigOperators
open QAlgorithms.Papers.Independent.Intakethird100.P35

attribute [local instance] Classical.propDecidable Classical.decEq

namespace P35Aux

set_option linter.unusedSectionVars false
variable {n : ℕ} {E : Type} [Fintype E]

def orient (G : EdgeGraph n E) (e : E) (x : Fin n) : Bool :=
  if G.left e = x then false else true

theorem netOut_lin (G : EdgeGraph n E) (f : Flow E) (v : Fin n) :
    netSourceOutflow G f v = ∑ e, (((if G.left e = v then 1 else 0) -
      (if G.right e = v then 1 else 0)) * (f e false - f e true)) := by
  unfold netSourceOutflow
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem netOut_sub (G : EdgeGraph n E) (f g : Flow E) (δ : ℝ) (v : Fin n) :
    netSourceOutflow G (fun e b => f e b - δ * g e b) v =
      netSourceOutflow G f v - δ * netSourceOutflow G g v := by
  rw [netOut_lin, netOut_lin, netOut_lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem netOut_sum {ι : Type} [Fintype ι] (G : EdgeGraph n E) (g : ι → Flow E) (v : Fin n) :
    netSourceOutflow G (fun e b => ∑ i, g i e b) v = ∑ i, netSourceOutflow G (g i) v := by
  simp only [netOut_lin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

theorem telescope : ∀ (l : ℕ) (a : Fin (l + 1) → ℝ),
    ∑ i : Fin l, (a i.castSucc - a i.succ) = a 0 - a (Fin.last l)
  | 0, a => by simp
  | l + 1, a => by
    rw [Fin.sum_univ_castSucc]
    have := telescope l (fun i => a i.castSucc)
    simp only [Fin.succ_castSucc] at *
    rw [this]
    simp [Fin.castSucc_zero]

/-- positive simple path. -/
structure PPath (G : EdgeGraph n E) (f : Flow E) (s x : Fin n) where
  l : ℕ
  v : Fin (l + 1) → Fin n
  ed : Fin l → E
  inj : Function.Injective v
  h0 : v 0 = s
  hl : v (Fin.last l) = x
  adj : ∀ i : Fin l,
    (G.left (ed i) = v i.castSucc ∧ G.right (ed i) = v i.succ) ∨
    (G.right (ed i) = v i.castSucc ∧ G.left (ed i) = v i.succ)
  pos : ∀ i : Fin l, 0 < f (ed i) (orient G (ed i) (v i.castSucc))

theorem PPath.ed_inj {G : EdgeGraph n E} {f : Flow E} {s x : Fin n} (P : PPath G f s x) :
    Function.Injective P.ed := by
  intro i j hij
  have hi := P.adj i
  have hj := P.adj j
  rw [hij] at hi
  have key : P.v i.castSucc = P.v j.castSucc ∨
      (P.v i.castSucc = P.v j.succ ∧ P.v i.succ = P.v j.castSucc) := by
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; rw [← h1, h3]
    · right; exact ⟨by rw [← h1, h4], by rw [← h2, h3]⟩
    · right; exact ⟨by rw [← h1, h4], by rw [← h2, h3]⟩
    · left; rw [← h1, h3]
  rcases key with h | ⟨h1, h2⟩
  · have := P.inj h
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · have a1 := P.inj h1
    have a2 := P.inj h2
    simp [Fin.ext_iff] at a1 a2
    omega

def arc (G : EdgeGraph n E) (f : Flow E) (x y : Fin n) : Prop :=
  ∃ e, (G.left e = x ∧ G.right e = y ∧ 0 < f e false) ∨
    (G.right e = x ∧ G.left e = y ∧ 0 < f e true)

theorem PPath.extend {G : EdgeGraph n E} {f : Flow E} {s x y : Fin n}
    (P : PPath G f s x) (h : arc G f x y) : Nonempty (PPath G f s y) := by
  by_cases hy : ∃ j, P.v j = y
  · obtain ⟨j, hj⟩ := hy
    have hjl : j.val ≤ P.l := by omega
    exact ⟨{
      l := j.val
      v := fun i => P.v (Fin.castLE (by omega) i)
      ed := fun i => P.ed (Fin.castLE hjl i)
      inj := by
        intro a b hab
        have := P.inj hab
        exact Fin.ext (by simpa [Fin.ext_iff] using this)
      h0 := by
        have : (Fin.castLE (by omega) (0 : Fin (j.val + 1)) : Fin (P.l + 1)) = 0 := by
          ext; simp
        simp only [this, P.h0]
      hl := by
        have : (Fin.castLE (by omega) (Fin.last j.val) : Fin (P.l + 1)) = j := by
          ext; simp
        simp only [this, hj]
      adj := by
        intro i
        have e1 : (Fin.castLE (by omega) i.castSucc : Fin (P.l + 1)) =
            (Fin.castLE hjl i).castSucc := by ext; simp
        have e2 : (Fin.castLE (by omega) i.succ : Fin (P.l + 1)) =
            (Fin.castLE hjl i).succ := by ext; simp
        simp only [e1, e2]
        exact P.adj _
      pos := by
        intro i
        have e1 : (Fin.castLE (by omega) i.castSucc : Fin (P.l + 1)) =
            (Fin.castLE hjl i).castSucc := by ext; simp
        simp only [e1]
        exact P.pos _ }⟩
  · push Not at hy
    obtain ⟨e, he⟩ := h
    have hxy : x ≠ y := by
      rcases he with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rw [← h1, ← h2]; exact G.separated e
      · rw [← h1, ← h2]; exact (G.separated e).symm
    exact ⟨{
      l := P.l + 1
      v := Fin.lastCases y P.v
      ed := Fin.lastCases e P.ed
      inj := by
        intro a b hab
        induction a using Fin.lastCases <;> induction b using Fin.lastCases
        · rfl
        · simp at hab; exact absurd hab.symm (hy _)
        · simp at hab; exact absurd hab (hy _)
        · simp at hab; rw [P.inj hab]
      h0 := by
        have : (0 : Fin (P.l + 2)) = (0 : Fin (P.l + 1)).castSucc := rfl
        rw [this, Fin.lastCases_castSucc, P.h0]
      hl := by simp
      adj := by
        intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.succ_last, Fin.lastCases_last,
            Fin.lastCases_castSucc, P.hl]
          rcases he with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        | cast i =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.succ_castSucc,
            Fin.lastCases_castSucc]
          exact P.adj i
      pos := by
        intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Fin.lastCases_castSucc, P.hl]
          rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · simp [orient, h1, h3]
          · have : G.left e ≠ x := by rw [h2]; exact hxy.symm
            simp [orient, this, h3]
        | cast i =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact P.pos i }⟩


def PPath.triv (G : EdgeGraph n E) (f : Flow E) (s : Fin n) : PPath G f s s where
  l := 0
  v := fun _ => s
  ed := Fin.elim0
  inj := fun a b _ => Fin.ext (by omega)
  h0 := rfl
  hl := rfl
  adj := fun i => i.elim0
  pos := fun i => i.elim0

theorem exists_ppath (G : EdgeGraph n E) (f : Flow E) (s t : Fin n)
    (hf : ∀ e b, 0 ≤ f e b)
    (hc : ∀ v, v ≠ s → v ≠ t → netSourceOutflow G f v = 0)
    (hpos : 0 < netSourceOutflow G f s) : Nonempty (PPath G f s t) := by
  by_contra hT
  set R := Finset.univ.filter (fun x => Nonempty (PPath G f s x)) with hR
  have hs : s ∈ R := by simp [hR]; exact ⟨PPath.triv G f s⟩
  have hsum : ∑ x ∈ R, netSourceOutflow G f x = netSourceOutflow G f s := by
    refine Finset.sum_eq_single s (fun x hx hxs => hc x hxs ?_) (fun h => absurd hs h)
    rintro rfl
    exact hT (by simpa [hR] using hx)
  have hle : ∑ x ∈ R, netSourceOutflow G f x ≤ 0 := by
    simp only [netOut_lin]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro e _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases hl : G.left e ∈ R <;> by_cases hr : G.right e ∈ R
    · simp [hl, hr]
    · have h0 : f e false = 0 := by
        by_contra hne
        have hp : 0 < f e false := lt_of_le_of_ne (hf e false) (Ne.symm hne)
        obtain ⟨P⟩ : Nonempty (PPath G f s (G.left e)) := by simpa [hR] using hl
        obtain ⟨Q⟩ := P.extend ⟨e, Or.inl ⟨rfl, rfl, hp⟩⟩
        exact hr (by simp [hR]; exact ⟨Q⟩)
      simp [hl, hr, h0]; linarith [hf e true]
    · have h0 : f e true = 0 := by
        by_contra hne
        have hp : 0 < f e true := lt_of_le_of_ne (hf e true) (Ne.symm hne)
        obtain ⟨P⟩ : Nonempty (PPath G f s (G.right e)) := by simpa [hR] using hr
        obtain ⟨Q⟩ := P.extend ⟨e, Or.inr ⟨rfl, rfl, hp⟩⟩
        exact hl (by simp [hR]; exact ⟨Q⟩)
      simp [hl, hr, h0]; linarith [hf e false]
    · simp [hl, hr]
  linarith


def PPath.toSEP {G : EdgeGraph n E} {f : Flow E} {s t : Fin n} (P : PPath G f s t) :
    SimpleEdgePath G s t :=
  ⟨⟨P.l, by
      have := Fintype.card_le_of_injective P.v P.inj
      simp at this; omega⟩, ⟨(P.v, P.ed), P.inj, P.h0, P.hl, P.adj⟩⟩

def ind {G : EdgeGraph n E} {s t : Fin n} (p : SimpleEdgePath G s t) (e : E) : ℝ :=
  if ∃ a, p.2.val.2 a = e then 1 else 0

theorem ind_nonneg {G : EdgeGraph n E} {s t : Fin n} (p : SimpleEdgePath G s t) (e : E) :
    0 ≤ ind p e := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one {G : EdgeGraph n E} {s t : Fin n} (p : SimpleEdgePath G s t) (e : E) :
    ind p e ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem ind_toSEP_pos {G : EdgeGraph n E} {f : Flow E} {s t : Fin n} (P : PPath G f s t) (e : E)
    (h : ∃ a, P.ed a = e) : ind P.toSEP e = 1 := if_pos h

theorem ind_toSEP_neg {G : EdgeGraph n E} {f : Flow E} {s t : Fin n} (P : PPath G f s t) (e : E)
    (h : ¬ ∃ a, P.ed a = e) : ind P.toSEP e = 0 := if_neg h

def mu (f : Flow E) : ℕ := (Finset.univ.filter (fun x : E × Bool => 0 < f x.1 x.2)).card

theorem decomp (G : EdgeGraph n E) (s t : Fin n) (hst : s ≠ t) (f : Flow E)
    (hf : ∀ e b, 0 ≤ f e b)
    (hc : ∀ v, v ≠ s → v ≠ t → netSourceOutflow G f v = 0) :
    ∃ w : SimpleEdgePath G s t → ℝ, (∀ p, 0 ≤ w p) ∧
      netSourceOutflow G f s ≤ ∑ p, w p ∧
      ∀ e, ∑ p, w p * ind p e ≤ f e false + f e true := by
  suffices H : ∀ N, ∀ f : Flow E, mu f = N → (∀ e b, 0 ≤ f e b) →
      (∀ v, v ≠ s → v ≠ t → netSourceOutflow G f v = 0) →
      ∃ w : SimpleEdgePath G s t → ℝ, (∀ p, 0 ≤ w p) ∧
      netSourceOutflow G f s ≤ ∑ p, w p ∧
      ∀ e, ∑ p, w p * ind p e ≤ f e false + f e true from H _ f rfl hf hc
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hN hf hc
  by_cases hpos : 0 < netSourceOutflow G f s
  · obtain ⟨P⟩ := exists_ppath G f s t hf hc hpos
    have hl : 0 < P.l := by
      by_contra h0
      have hl0 : P.l = 0 := by omega
      apply hst
      have : P.v 0 = P.v (Fin.last P.l) := by congr 1; ext; simp [hl0]
      exact P.h0.symm.trans (this.trans P.hl)
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ
      (fun i => f (P.ed i) (orient G (P.ed i) (P.v i.castSucc))) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
    set δ := f (P.ed i0) (orient G (P.ed i0) (P.v i0.castSucc)) with hδdef
    have hδ : 0 < δ := P.pos i0
    set g : Flow E := fun e b => ∑ i, (if P.ed i = e ∧ orient G (P.ed i) (P.v i.castSucc) = b
      then (1 : ℝ) else 0) with hgdef
    have hcount : ∀ e, ∑ i, (if P.ed i = e then (1 : ℝ) else 0) = ind P.toSEP e := by
      intro e
      by_cases h : ∃ a, P.ed a = e
      · obtain ⟨a, ha⟩ := h
        rw [Finset.sum_eq_single a]
        · rw [ind_toSEP_pos P e ⟨a, ha⟩]; simp [ha]
        · intro b _ hb
          simp only [ite_eq_right_iff]
          intro heq
          exact absurd (P.ed_inj (heq.trans ha.symm)) hb
        · simp
      · push Not at h
        have : ind P.toSEP e = 0 := ind_toSEP_neg P e (by push Not; exact h)
        rw [this]
        exact Finset.sum_eq_zero fun i _ => by simp [h i]
    have hg_sum : ∀ e, g e false + g e true = ind P.toSEP e := by
      intro e
      rw [← hcount, hgdef, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize orient G (P.ed i) (P.v i.castSucc) = o
      by_cases h : P.ed i = e <;> cases o <;> simp [h]
    have hg_nn : ∀ e b, 0 ≤ g e b := fun e b =>
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    have hg_le : ∀ e b, g e b ≤ 1 := by
      intro e b
      have h1 : g e b ≤ g e false + g e true := by
        cases b <;> linarith [hg_nn e false, hg_nn e true]
      rw [hg_sum] at h1
      linarith [ind_le_one P.toSEP e]
    have hg_pos : ∀ e b, 0 < g e b → δ ≤ f e b := by
      intro e b h
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
      split_ifs at hi with hh
      · obtain ⟨rfl, rfl⟩ := hh
        exact hi0 i (Finset.mem_univ _)
      · exact absurd rfl hi
    have hg_i0 : g (P.ed i0) (orient G (P.ed i0) (P.v i0.castSucc)) = 1 := by
      refine le_antisymm (hg_le _ _) ?_
      have := Finset.single_le_sum (f := fun i => if P.ed i = P.ed i0 ∧
        orient G (P.ed i) (P.v i.castSucc) = orient G (P.ed i0) (P.v i0.castSucc)
        then (1 : ℝ) else 0) (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i0)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> simp [hgdef]
    have hg_net : ∀ v, netSourceOutflow G g v =
        (if P.v 0 = v then 1 else 0) - (if P.v (Fin.last P.l) = v then 1 else 0) := by
      intro v
      rw [hgdef, netOut_sum, ← telescope P.l (fun j => if P.v j = v then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [netOut_lin, Finset.sum_eq_single (P.ed i)]
      · have hne : P.v i.castSucc ≠ P.v i.succ := by
          intro h
          have := P.inj h
          simp [Fin.ext_iff] at this
        rcases P.adj i with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ho : orient G (P.ed i) (P.v i.castSucc) = false := by simp [orient, h1]
          simp only [ho, h1, h2]
          simp
        · have ho : orient G (P.ed i) (P.v i.castSucc) = true := by
            simp [orient, h2, hne.symm]
          simp only [ho, h1, h2]
          by_cases ha : P.v i.castSucc = v <;> by_cases hb : P.v i.succ = v <;> simp [ha, hb]
      · intro e _ he
        have : ∀ b, (if P.ed i = e ∧ orient G (P.ed i) (P.v i.castSucc) = b
          then (1 : ℝ) else 0) = 0 := fun b => by
            rw [if_neg]; rintro ⟨h, -⟩; exact he h.symm
        simp [this]
      · simp
    set f' : Flow E := fun e b => f e b - δ * g e b with hf'def
    have hf'0 : ∀ e b, 0 ≤ f' e b := by
      intro e b
      simp only [hf'def]
      rcases (hg_nn e b).lt_or_eq with h | h
      · have := hg_pos e b h
        nlinarith [hg_le e b]
      · rw [← h]; simp [hf e b]
    have hf'c : ∀ v, v ≠ s → v ≠ t → netSourceOutflow G f' v = 0 := by
      intro v hvs hvt
      rw [hf'def, netOut_sub, hg_net, hc v hvs hvt, P.h0, P.hl]
      simp [Ne.symm hvs, Ne.symm hvt]
    have hf's : netSourceOutflow G f' s = netSourceOutflow G f s - δ := by
      rw [hf'def, netOut_sub, hg_net, P.h0, P.hl, if_neg (Ne.symm hst)]
      simp
    have hmu : mu f' < N := by
      rw [← hN]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(P.ed i0, orient G (P.ed i0) (P.v i0.castSucc)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hδ
        · simp [hf'def, hg_i0, ← hδdef]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have : f' x.1 x.2 ≤ f x.1 x.2 := by
          simp only [hf'def]; nlinarith [hg_nn x.1 x.2]
        linarith
    obtain ⟨w', hw'0, hw'1, hw'2⟩ := ih _ hmu f' rfl hf'0 hf'c
    refine ⟨fun p => w' p + if p = P.toSEP then δ else 0, ?_, ?_, ?_⟩
    · intro p
      have := hw'0 p
      show 0 ≤ w' p + _
      split_ifs <;> linarith
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
      linarith
    · intro e
      have h2 := hw'2 e
      have h3 := hg_sum e
      simp only [hf'def] at h2
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      nlinarith
  · refine ⟨fun _ => 0, fun _ => le_refl _, ?_, ?_⟩
    · simp; linarith
    · intro e; simp; linarith [hf e false, hf e true]


theorem sigma_lab_eq {L : E → ℕ} {ι : Type} (U : E → Finset ι)
    (lab : (e : E) → (i : ι) → i ∈ U e → Fin (L e))
    (hlab : ∀ e i j hi hj, lab e i hi = lab e j hj → i = j) :
    ∀ e1 e2 (_ : e1 = e2) i j hi hj,
      (⟨e1, lab e1 i hi⟩ : Σ e, Fin (L e)) = ⟨e2, lab e2 j hj⟩ → i = j := by
  rintro e1 e2 rfl i j hi hj h
  exact hlab e1 i j hi hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem packing_exists {r : ℕ} (G : EdgeGraph n E) (s t : Fin r → Fin n) (M : ℕ)
    (c : E → ℝ) (w : ∀ j, SimpleEdgePath G (s j) (t j) → ℝ) (hw : ∀ j p, 0 ≤ w j p)
    (hload : ∀ e, ∑ j, ∑ p, w j p * ind p e ≤ c e) :
    ∃ P : Packing G (fun e => ⌊(M : ℝ) * c e⌋₊) s t, ∀ j,
      (M : ℝ) * ∑ p, w j p - pathCount G (s j) (t j) ≤ P.count j := by
  set L : E → ℕ := fun e => ⌊(M : ℝ) * c e⌋₊ with hL
  set a : ∀ j, SimpleEdgePath G (s j) (t j) → ℕ := fun j p => ⌊(M : ℝ) * w j p⌋₊ with ha
  set cnt : Fin r → ℕ := fun j => ∑ p, a j p with hcnt
  have hcard : ∀ j, Fintype.card (Σ p : SimpleEdgePath G (s j) (t j), Fin (a j p)) = cnt j := by
    intro j; simp [Fintype.card_sigma, hcnt]
  let σ : ∀ j, Fin (cnt j) ≃ Σ p : SimpleEdgePath G (s j) (t j), Fin (a j p) :=
    fun j => (Fintype.equivFinOfCardEq (hcard j)).symm
  let q : (i : Σ j, Fin (cnt j)) → SimpleEdgePath G (s i.1) (t i.1) := fun i => (σ i.1 i.2).1
  let U : E → Finset (Σ j, Fin (cnt j)) :=
    fun e => Finset.univ.filter (fun i => ∃ x, (q i).2.val.2 x = e)
  have hU : ∀ e, (U e).card ≤ L e := by
    intro e
    have hc1 : (U e).card = ∑ j, ∑ p, a j p * (if ∃ x, p.2.val.2 x = e then 1 else 0) := by
      simp only [U, Finset.card_filter]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp (σ j).symm, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hq : ∀ b, (σ j ((σ j).symm ⟨p, b⟩)).1 = p := fun b => by
        rw [Equiv.apply_symm_apply]
      have hq2 : ∀ b : Fin (a j p), (if ∃ x, (q ⟨j, (σ j).symm ⟨p, b⟩⟩).2.val.2 x = e then 1 else 0)
          = (if ∃ x, p.2.val.2 x = e then 1 else 0) := fun b => by
        exact congrArg (fun p' : SimpleEdgePath G (s j) (t j) =>
          if ∃ x, p'.2.val.2 x = e then (1 : ℕ) else 0) (hq b)
      rw [Finset.sum_congr rfl fun b _ => hq2 b]
      simp [Finset.sum_const, mul_comm]
    rw [hc1, hL]
    apply Nat.le_floor
    push_cast
    calc (∑ j, ∑ p, (a j p : ℝ) * (if ∃ x, p.2.val.2 x = e then (1 : ℝ) else 0))
        ≤ ∑ j, ∑ p, ((M : ℝ) * w j p) * ind p e := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => ?_
          apply mul_le_mul _ (le_refl _) (ind_nonneg p e)
          · exact mul_nonneg (Nat.cast_nonneg _) (hw j p)
          · exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw j p))
      _ = (M : ℝ) * ∑ j, ∑ p, w j p * ind p e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ ≤ (M : ℝ) * c e := mul_le_mul_of_nonneg_left (hload e) (Nat.cast_nonneg _)
  let lab : (e : E) → (i : Σ j, Fin (cnt j)) → i ∈ U e → Fin (L e) :=
    fun e i h => Fin.castLE (hU e) ((U e).equivFin ⟨i, h⟩)
  have hlab : ∀ e i j hi hj, lab e i hi = lab e j hj → i = j := by
    intro e i j hi hj h
    have h2 : (U e).equivFin ⟨i, hi⟩ = (U e).equivFin ⟨j, hj⟩ := by
      simp only [lab] at h
      exact Fin.castLE_injective _ h
    have := (U e).equivFin.injective h2
    simpa using this
  let path : (i : Σ j, Fin (cnt j)) → SimpleEdgePath (copyGraph G L) (s i.1) (t i.1) :=
    fun i => ⟨(q i).1, ⟨((q i).2.val.1, fun x => ⟨(q i).2.val.2 x,
      lab _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩)⟩),
      (q i).2.prop.1, (q i).2.prop.2.1, (q i).2.prop.2.2.1, (q i).2.prop.2.2.2⟩⟩
  refine ⟨⟨cnt, path, ?_⟩, ?_⟩
  · intro i j hij x y h
    exact hij (sigma_lab_eq U lab hlab _ _ (congrArg Sigma.fst h) i j _ _ h)
  · intro j
    show _ ≤ ((∑ p, a j p : ℕ) : ℝ)
    push_cast
    have : ∀ p, (M : ℝ) * w j p - 1 ≤ (a j p : ℝ) := fun p => by
      have := Nat.lt_floor_add_one ((M : ℝ) * w j p)
      simp only [ha]; linarith
    calc (M : ℝ) * ∑ p, w j p - pathCount G (s j) (t j)
        = ∑ p, ((M : ℝ) * w j p - 1) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [pathCount]
      _ ≤ _ := Finset.sum_le_sum fun p _ => this p


theorem cont_netOut (G : EdgeGraph n E) (v : Fin n) :
    Continuous (fun f : Flow E => netSourceOutflow G f v) := by
  simp only [netOut_lin]
  fun_prop

theorem single_max (G : EdgeGraph n E) (c : E → ℝ) (hc : ∀ a, 0 ≤ c a) (s t : Fin n) :
    ∃ f0, SingleFeasible G c s t f0 ∧
      singlePairFlowValue G c s t ≤ netSourceOutflow G f0 s := by
  set K := {f : Flow E | SingleFeasible G c s t f} with hK
  have hKeq : K = (⋂ e, ⋂ b, {f : Flow E | 0 ≤ f e b}) ∩ (⋂ e, {f : Flow E | f e false + f e true ≤ c e}) ∩
      (⋂ v, ⋂ (_ : v ≠ s), ⋂ (_ : v ≠ t), {f : Flow E | netSourceOutflow G f v = 0}) := by
    ext f; simp [hK, SingleFeasible, and_assoc]
  have hclosed : IsClosed K := by
    rw [hKeq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun e => isClosed_iInter fun b =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun e => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (cont_netOut G v) continuous_const
  have hsub : K ⊆ Set.Icc 0 (fun e _ => c e) := by
    intro f hf
    obtain ⟨h0, h1, -⟩ := hf
    refine ⟨fun e b => h0 e b, fun e b => ?_⟩
    have := h1 e
    cases b <;> simp <;> linarith [h0 e false, h0 e true]
  have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hsub
  have h0K : (fun _ _ => (0 : ℝ)) ∈ K := by
    refine ⟨fun _ _ => le_refl _, fun e => by simp [hc e], fun v _ _ => by simp [netSourceOutflow]⟩
  obtain ⟨f0, hf0, hmax⟩ := hcomp.exists_isMaxOn ⟨_, h0K⟩ (cont_netOut G s).continuousOn
  refine ⟨f0, hf0, csSup_le ⟨0, _, h0K, by simp [netSourceOutflow]⟩ ?_⟩
  rintro z ⟨f, hf, rfl⟩
  exact hmax hf

theorem conc_compact {r : ℕ} (G : EdgeGraph n E) (c : E → ℝ) (hc : ∀ a, 0 ≤ c a)
    (s t : Fin r → Fin n) :
    IsCompact {f : Fin r → Flow E | ConcurrentFeasible G c s t f} ∧
      (fun _ _ _ => (0 : ℝ)) ∈ {f : Fin r → Flow E | ConcurrentFeasible G c s t f} := by
  set K := {f : Fin r → Flow E | ConcurrentFeasible G c s t f} with hK
  have hKeq : K = (⋂ i, ⋂ e, ⋂ b, {f : Fin r → Flow E | 0 ≤ f i e b}) ∩
      (⋂ e, {f : Fin r → Flow E | ∑ i, (f i e false + f i e true) ≤ c e}) ∩
      (⋂ i, ⋂ v, ⋂ (_ : v ≠ s i), ⋂ (_ : v ≠ t i),
        {f : Fin r → Flow E | netSourceOutflow G (f i) v = 0}) := by
    ext f; simp [hK, ConcurrentFeasible, and_assoc]
  have hclosed : IsClosed K := by
    rw [hKeq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun e => isClosed_iInter fun b =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun e => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_iInter fun _ =>
        isClosed_eq ((cont_netOut G v).comp (continuous_apply i)) continuous_const
  have hsub : K ⊆ Set.Icc 0 (fun _ e _ => c e) := by
    intro f hf
    obtain ⟨h0, h1, -⟩ := hf
    refine ⟨fun i e b => h0 i e b, fun i e b => ?_⟩
    have h2 := h1 e
    have h3 : f i e false + f i e true ≤ ∑ j, (f j e false + f j e true) :=
      Finset.single_le_sum (f := fun j => f j e false + f j e true)
        (fun j _ => add_nonneg (h0 j e false) (h0 j e true)) (Finset.mem_univ i)
    cases b <;> simp <;> linarith [h0 i e false, h0 i e true]
  refine ⟨isCompact_Icc.of_isClosed_subset hclosed hsub, ?_⟩
  refine ⟨fun _ _ _ => le_refl _, fun e => by simp [hc e], fun _ v _ _ => by simp [netSourceOutflow]⟩

theorem decomp_conc {r : ℕ} (G : EdgeGraph n E) (c : E → ℝ) (s t : Fin r → Fin n)
    (hst : ∀ i, s i ≠ t i) (f : Fin r → Flow E) (hf : ConcurrentFeasible G c s t f) :
    ∃ w : ∀ j, SimpleEdgePath G (s j) (t j) → ℝ, (∀ j p, 0 ≤ w j p) ∧
      (∀ j, netSourceOutflow G (f j) (s j) ≤ ∑ p, w j p) ∧
      ∀ e, ∑ j, ∑ p, w j p * ind p e ≤ c e := by
  have := fun j => decomp G (s j) (t j) (hst j) (f j) (fun e b => hf.1 j e b)
    (fun v h1 h2 => hf.2.2 j v h1 h2)
  choose w hw0 hw1 hw2 using this
  refine ⟨w, hw0, hw1, fun e => le_trans (Finset.sum_le_sum fun j _ => hw2 j e) (hf.2.1 e)⟩


theorem PPath.flow_facts {G : EdgeGraph n E} {h : Flow E} {s t : Fin n} (P : PPath G h s t)
    (hst : s ≠ t) : ∃ δ : ℝ, 0 < δ ∧ ∃ u : Flow E, (∀ e b, 0 ≤ u e b) ∧
      (∀ e, u e false + u e true ≤ 1) ∧ (∀ e b, 0 < u e b → δ ≤ h e b) ∧
      ∀ v, netSourceOutflow G u v = (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
  have hl : 0 < P.l := by
    by_contra h0
    have hl0 : P.l = 0 := by omega
    apply hst
    have : P.v 0 = P.v (Fin.last P.l) := by congr 1; ext; simp [hl0]
    exact P.h0.symm.trans (this.trans P.hl)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ
    (fun i => h (P.ed i) (orient G (P.ed i) (P.v i.castSucc))) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  refine ⟨h (P.ed i0) (orient G (P.ed i0) (P.v i0.castSucc)), P.pos i0, ?_⟩
  set g : Flow E := fun e b => ∑ i, (if P.ed i = e ∧ orient G (P.ed i) (P.v i.castSucc) = b
    then (1 : ℝ) else 0) with hgdef
  have hcount : ∀ e, ∑ i, (if P.ed i = e then (1 : ℝ) else 0) = ind P.toSEP e := by
    intro e
    by_cases h : ∃ a, P.ed a = e
    · obtain ⟨a, ha⟩ := h
      rw [Finset.sum_eq_single a]
      · rw [ind_toSEP_pos P e ⟨a, ha⟩]; simp [ha]
      · intro b _ hb
        simp only [ite_eq_right_iff]
        intro heq
        exact absurd (P.ed_inj (heq.trans ha.symm)) hb
      · simp
    · push Not at h
      have : ind P.toSEP e = 0 := ind_toSEP_neg P e (by push Not; exact h)
      rw [this]
      exact Finset.sum_eq_zero fun i _ => by simp [h i]
  have hg_sum : ∀ e, g e false + g e true = ind P.toSEP e := by
    intro e
    rw [← hcount, hgdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize orient G (P.ed i) (P.v i.castSucc) = o
    by_cases h : P.ed i = e <;> cases o <;> simp [h]
  refine ⟨g, fun e b => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro e; rw [hg_sum]; exact ind_le_one _ _
  · intro e b hpos
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    split_ifs at hi with hh
    · obtain ⟨rfl, rfl⟩ := hh
      exact hi0 i (Finset.mem_univ _)
    · exact absurd rfl hi
  · intro v
    suffices H : netSourceOutflow G g v = (if P.v 0 = v then 1 else 0) -
        (if P.v (Fin.last P.l) = v then 1 else 0) by rw [H, P.h0, P.hl]
    rw [hgdef, netOut_sum, ← telescope P.l (fun j => if P.v j = v then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [netOut_lin, Finset.sum_eq_single (P.ed i)]
    · have hne : P.v i.castSucc ≠ P.v i.succ := by
        intro h
        have := P.inj h
        simp [Fin.ext_iff] at this
      rcases P.adj i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ho : orient G (P.ed i) (P.v i.castSucc) = false := by simp [orient, h1]
        simp only [ho, h1, h2]
        simp
      · have ho : orient G (P.ed i) (P.v i.castSucc) = true := by
          simp [orient, h2, hne.symm]
        simp only [ho, h1, h2]
        by_cases ha : P.v i.castSucc = v <;> by_cases hb : P.v i.succ = v <;> simp [ha, hb]
    · intro e _ he
      have : ∀ b, (if P.ed i = e ∧ orient G (P.ed i) (P.v i.castSucc) = b
        then (1 : ℝ) else 0) = 0 := fun b => by
          rw [if_neg]; rintro ⟨h, -⟩; exact he h.symm
      simp [this]
    · simp

theorem sum_net_eq (G : EdgeGraph n E) (f : Flow E) (A : Finset (Fin n)) :
    ∑ v ∈ A, netSourceOutflow G f v = ∑ e, (((if G.left e ∈ A then 1 else 0) -
      (if G.right e ∈ A then 1 else 0)) * (f e false - f e true)) := by
  simp only [netOut_lin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

theorem sum_net_single (G : EdgeGraph n E) (f : Flow E) (s t : Fin n)
    (hc : ∀ v, v ≠ s → v ≠ t → netSourceOutflow G f v = 0) (A : Finset (Fin n))
    (hs : s ∈ A) (ht : t ∉ A) : ∑ v ∈ A, netSourceOutflow G f v = netSourceOutflow G f s := by
  refine Finset.sum_eq_single s (fun v hv hvs => hc v hvs ?_) (fun h => absurd hs h)
  rintro rfl; exact ht hv

theorem weak_dual (G : EdgeGraph n E) (c : E → ℝ) (f : Flow E) (s t : Fin n)
    (hf : SingleFeasible G c s t f) (A : Finset (Fin n)) (hs : s ∈ A) (ht : t ∉ A) :
    netSourceOutflow G f s ≤ cutCapacity G c A := by
  rw [← sum_net_single G f s t hf.2.2 A hs ht, sum_net_eq]
  unfold cutCapacity
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 := hf.1 e false
  have h2 := hf.1 e true
  have h3 := hf.2.1 e
  by_cases hl : G.left e ∈ A <;> by_cases hr : G.right e ∈ A <;> simp [hl, hr] <;> linarith

theorem cut_compl (G : EdgeGraph n E) (c : E → ℝ) (A : Finset (Fin n)) :
    cutCapacity G c Aᶜ = cutCapacity G c A := by
  unfold cutCapacity
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hl : G.left e ∈ A <;> by_cases hr : G.right e ∈ A <;> simp [hl, hr]

theorem maxflow_mincut (G : EdgeGraph n E) (c : E → ℝ) (s t : Fin n) (hst : s ≠ t)
    (f0 : Flow E) (hf0 : SingleFeasible G c s t f0)
    (hmax : ∀ f, SingleFeasible G c s t f → netSourceOutflow G f s ≤ netSourceOutflow G f0 s) :
    ∃ A : Finset (Fin n), s ∈ A ∧ t ∉ A ∧ cutCapacity G c A = netSourceOutflow G f0 s := by
  set h : Flow E := fun e b => c e - (f0 e b - f0 e (!b)) with hh
  by_cases hT : Nonempty (PPath G h s t)
  · exfalso
    obtain ⟨P⟩ := hT
    obtain ⟨δ, hδ, u, hu0, hu1, hu2, hu3⟩ := P.flow_facts hst
    set d : E → ℝ := fun e => (f0 e false - f0 e true) + δ * (u e false - u e true) with hd
    have hdb : ∀ e, -c e ≤ d e ∧ d e ≤ c e := by
      intro e
      have a1 := hf0.1 e false
      have a2 := hf0.1 e true
      have a3 := hf0.2.1 e
      have b1 := hu0 e false
      have b2 := hu0 e true
      have b3 := hu1 e
      simp only [hd]
      constructor
      · rcases b2.lt_or_eq with p | p
        · have := hu2 e true p
          simp [hh] at this
          nlinarith
        · rw [← p]; nlinarith
      · rcases b1.lt_or_eq with p | p
        · have := hu2 e false p
          simp [hh] at this
          nlinarith
        · rw [← p]; nlinarith
    set f' : Flow E := fun e b => if b then max (-d e) 0 else max (d e) 0 with hf'
    have hdiff : ∀ e, f' e false - f' e true = d e := by
      intro e; simp only [hf']
      simp only [Bool.false_eq_true, if_false, if_true]
      rcases le_total (d e) 0 with p | p
      · rw [max_eq_right p, max_eq_left (by linarith)]; ring
      · rw [max_eq_left p, max_eq_right (by linarith)]; ring
    have hnet : ∀ v, netSourceOutflow G f' v = netSourceOutflow G f0 v + δ * netSourceOutflow G u v := by
      intro v
      rw [netOut_lin, netOut_lin, netOut_lin, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hdiff]; simp only [hd]; ring
    have hfeas : SingleFeasible G c s t f' := by
      refine ⟨fun e b => ?_, fun e => ?_, fun v h1 h2 => ?_⟩
      · cases b <;> simp [hf']
      · simp only [hf', Bool.false_eq_true, if_false, if_true]
        have := hdb e
        rcases le_total (d e) 0 with p | p
        · rw [max_eq_right p, max_eq_left (by linarith)]; linarith
        · rw [max_eq_left p, max_eq_right (by linarith)]; linarith
      · rw [hnet, hf0.2.2 v h1 h2, hu3, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; ring
    have := hmax f' hfeas
    rw [hnet, hu3, if_pos rfl, if_neg (Ne.symm hst)] at this
    linarith
  · set A := Finset.univ.filter (fun x => Nonempty (PPath G h s x)) with hA
    have hs : s ∈ A := by simp [hA]; exact ⟨PPath.triv G h s⟩
    have ht : t ∉ A := by simpa [hA] using hT
    refine ⟨A, hs, ht, ?_⟩
    rw [← sum_net_single G f0 s t hf0.2.2 A hs ht, sum_net_eq]
    unfold cutCapacity
    refine Finset.sum_congr rfl fun e _ => ?_
    have a1 := hf0.1 e false
    have a2 := hf0.1 e true
    have a3 := hf0.2.1 e
    by_cases hl : G.left e ∈ A <;> by_cases hr : G.right e ∈ A
    · simp [hl, hr]
    · have : h e false ≤ 0 := by
        by_contra hne
        push Not at hne
        obtain ⟨Q⟩ : Nonempty (PPath G h s (G.left e)) := by simpa [hA] using hl
        obtain ⟨Q'⟩ := Q.extend ⟨e, Or.inl ⟨rfl, rfl, hne⟩⟩
        exact hr (by simp [hA]; exact ⟨Q'⟩)
      simp [hh] at this
      simp [hl, hr]; linarith
    · have : h e true ≤ 0 := by
        by_contra hne
        push Not at hne
        obtain ⟨Q⟩ : Nonempty (PPath G h s (G.right e)) := by simpa [hA] using hr
        obtain ⟨Q'⟩ := Q.extend ⟨e, Or.inr ⟨rfl, rfl, hne⟩⟩
        exact hl (by simp [hA]; exact ⟨Q'⟩)
      simp [hh] at this
      simp [hl, hr]; linarith
    · simp [hl, hr]


theorem pair_info (G : EdgeGraph n E) (c : E → ℝ) (hc : ∀ a, 0 ≤ c a) (s t : Fin n)
    (hst : s ≠ t) :
    (∃ f0, SingleFeasible G c s t f0 ∧ netSourceOutflow G f0 s = singlePairFlowValue G c s t) ∧
    (∀ f, SingleFeasible G c s t f → netSourceOutflow G f s ≤ singlePairFlowValue G c s t) ∧
    (∀ B : Finset (Fin n), s ∈ B → t ∉ B → singlePairFlowValue G c s t ≤ cutCapacity G c B) ∧
    (∃ A : Finset (Fin n), s ∈ A ∧ t ∉ A ∧ cutCapacity G c A = singlePairFlowValue G c s t) := by
  have hbdd : BddAbove {z | ∃ f, SingleFeasible G c s t f ∧ z = netSourceOutflow G f s} := by
    refine ⟨cutCapacity G c {s}, ?_⟩
    rintro z ⟨f, hf, rfl⟩
    exact weak_dual G c f s t hf {s} (by simp) (by simpa using hst.symm)
  have hle : ∀ f, SingleFeasible G c s t f → netSourceOutflow G f s ≤ singlePairFlowValue G c s t :=
    fun f hf => le_csSup hbdd ⟨f, hf, rfl⟩
  obtain ⟨f0, hf0, hge⟩ := single_max G c hc s t
  have heq : netSourceOutflow G f0 s = singlePairFlowValue G c s t := le_antisymm (hle f0 hf0) hge
  have hne : {z | ∃ f, SingleFeasible G c s t f ∧ z = netSourceOutflow G f s}.Nonempty :=
    ⟨_, f0, hf0, rfl⟩
  refine ⟨⟨f0, hf0, heq⟩, hle, fun B hs ht => ?_, ?_⟩
  · refine csSup_le hne ?_
    rintro z ⟨f, hf, rfl⟩
    exact weak_dual G c f s t hf B hs ht
  · obtain ⟨A, hs, ht, hA⟩ := maxflow_mincut G c s t hst f0 hf0
      (fun f hf => (hle f hf).trans hge)
    exact ⟨A, hs, ht, hA.trans heq⟩

end P35Aux

open P35Aux

theorem solution {n e : ℕ} (G : EdgeGraph n (Fin e))
    (hSimple : IsSimple G) (c : Fin e → ℝ) (hc : ∀ a, 0 ≤ c a)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    steinerValue G c S = connectivityValue G c S ∧
    (∃ p : TerminalPair S,
      singlePairFlowValue G c p.val.1 p.val.2 = connectivityValue G c S ∧
      ∀ q : TerminalPair S,
        singlePairFlowValue G c p.val.1 p.val.2 ≤ singlePairFlowValue G c q.val.1 q.val.2) ∧
    (∃ A, SteinerCut S A ∧ cutCapacity G c A = steinerValue G c S ∧
      ∀ B, SteinerCut S B → cutCapacity G c A ≤ cutCapacity G c B) ∧
    (∃ f, ConnectivityFeasible G c S (connectivityValue G c S) f) := by
  have hpne : ∀ p : TerminalPair S, p.val.1 ≠ p.val.2 := fun p => ne_of_lt p.2.2.2
  have info := fun p : TerminalPair S => pair_info G c hc p.val.1 p.val.2 (hpne p)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne : (Finset.univ : Finset (TerminalPair S)).Nonempty := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨(a, b), ha, hb, h⟩, Finset.mem_univ _⟩
    · exact ⟨⟨(b, a), hb, ha, h⟩, Finset.mem_univ _⟩
  obtain ⟨p0, -, hp0⟩ := Finset.exists_min_image Finset.univ
    (fun p : TerminalPair S => singlePairFlowValue G c p.val.1 p.val.2) hne
  set V := singlePairFlowValue G c p0.val.1 p0.val.2 with hV
  choose fp hfp hfpv using fun p => (info p).1
  have hfeas : ConnectivityFeasible G c S V fp := fun p =>
    ⟨hfp p, by rw [hfpv p]; exact hp0 p (Finset.mem_univ _)⟩
  have hconn : connectivityValue G c S = V := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨fp, hfeas⟩, ?_⟩
    rintro z ⟨f, hf⟩
    exact (hf p0).2.trans ((info p0).2.1 _ (hf p0).1)
  have hcutlb : ∀ B, SteinerCut S B → V ≤ cutCapacity G c B := by
    rintro B ⟨x, hx, y, hy, hxB, hyB⟩
    have hxy : x ≠ y := by rintro rfl; exact hyB hxB
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (hp0 ⟨(x, y), hx, hy, h⟩ (Finset.mem_univ _)).trans
        ((info ⟨(x, y), hx, hy, h⟩).2.2.1 B hxB hyB)
    · rw [← cut_compl]
      exact (hp0 ⟨(y, x), hy, hx, h⟩ (Finset.mem_univ _)).trans
        ((info ⟨(y, x), hy, hx, h⟩).2.2.1 Bᶜ (by simpa using hyB) (by simpa using hxB))
  obtain ⟨A0, hA0s, hA0t, hA0⟩ := (info p0).2.2.2
  have hA0S : SteinerCut S A0 := ⟨_, p0.2.1, _, p0.2.2.1, hA0s, hA0t⟩
  have hstein : steinerValue G c S = V := by
    apply IsLeast.csInf_eq
    refine ⟨⟨A0, hA0S, hA0.symm⟩, ?_⟩
    rintro z ⟨B, hB, rfl⟩
    exact hcutlb B hB
  refine ⟨hstein.trans hconn.symm, ⟨p0, hconn.symm, fun q => hp0 q (Finset.mem_univ _)⟩,
    ⟨A0, hA0S, hA0.trans hstein.symm, fun B hB => hA0 ▸ hcutlb B hB⟩, ⟨fp, hconn ▸ hfeas⟩⟩

