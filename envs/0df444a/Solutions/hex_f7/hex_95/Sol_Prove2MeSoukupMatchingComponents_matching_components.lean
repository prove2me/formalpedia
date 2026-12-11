-- Prove2me | solution 1 for Prove2MeSoukupMatchingComponents.matching_components
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:47:44.133993+00:00
-- url     : https://prove2.me/submissions/583184db-cf30-479d-8686-7894fac8fa52

import Mathlib
import Definitions.hex_3d.hex_4d.Def_Prove2MeSoukupMatchingComponents

open Prove2MeSoukupMatchingComponents

section SMCsec
variable {L U : Type*} (R : L → U → Prop)

lemma smc_symm {x y : L ⊕ U} (h : OriginalAdj R x y) : OriginalAdj R y x := by
  rcases x with x | x <;> rcases y with y | y <;> simp_all [OriginalAdj]

lemma smc_irrefl (x : L ⊕ U) : ¬ OriginalAdj R x x := by
  rcases x with x | x <;> simp [OriginalAdj]

lemma smc_ne {a b : L ⊕ U} (h : OriginalAdj R a b) : a.isLeft ≠ b.isLeft := by
  rcases a with a | a <;> rcases b with b | b <;> simp_all [OriginalAdj]

lemma smc_sp {a b c d : L ⊕ U} (h1 : OriginalAdj R a b) (h2 : OriginalAdj R c d)
    (hs : c.isLeft = a.isLeft) : d.isLeft = b.isLeft := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp_all [OriginalAdj]

lemma smc_s2 {a b c : L ⊕ U} (h1 : OriginalAdj R a b) (h2 : OriginalAdj R b c) :
    c.isLeft = a.isLeft := smc_sp R (smc_symm R h1) h2 rfl

def smcG : SimpleGraph (L ⊕ U) where
  Adj := OriginalAdj R
  symm := ⟨fun _ _ h => smc_symm R h⟩
  loopless := ⟨fun x h => smc_irrefl R x h⟩

def smcS (s t : (L ⊕ U) × (L ⊕ U)) : Prop :=
  s.1 ≠ s.2 ∧ t.1 ≠ t.2 ∧
    ((OriginalAdj R s.1 t.1 ∧ OriginalAdj R s.2 t.2) ∨
      (OriginalAdj R s.1 t.2 ∧ OriginalAdj R s.2 t.1))

def smcAct (s : (L ⊕ U) × (L ⊕ U)) : Prop := ∃ t, smcS R s t

abbrev smcE := Relation.ReflTransGen (smcS R)
abbrev smcC := Relation.ReflTransGen (OriginalAdj R)

lemma smcS_symm {s t : (L ⊕ U) × (L ⊕ U)} (h : smcS R s t) : smcS R t s := by
  obtain ⟨h1, h2, h3 | h3⟩ := h
  · exact ⟨h2, h1, Or.inl ⟨smc_symm R h3.1, smc_symm R h3.2⟩⟩
  · exact ⟨h2, h1, Or.inr ⟨smc_symm R h3.2, smc_symm R h3.1⟩⟩

lemma smcS_swap {s t : (L ⊕ U) × (L ⊕ U)} (h : smcS R s t) : smcS R t s.swap := by
  obtain ⟨h1, h2, h3 | h3⟩ := h
  · exact ⟨h2, fun e => h1 e.symm, Or.inr ⟨smc_symm R h3.1, smc_symm R h3.2⟩⟩
  · exact ⟨h2, fun e => h1 e.symm, Or.inl ⟨smc_symm R h3.2, smc_symm R h3.1⟩⟩

lemma smcAct_of_step {s t : (L ⊕ U) × (L ⊕ U)} (h : smcS R s t) : smcAct R t :=
  ⟨s, smcS_symm R h⟩

lemma smcAct_swap {s : (L ⊕ U) × (L ⊕ U)} (h : smcAct R s) : smcAct R s.swap := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, smcS_symm R (smcS_swap R ht)⟩

lemma smcE_swap {s : (L ⊕ U) × (L ⊕ U)} (h : smcAct R s) : smcE R s s.swap := by
  obtain ⟨t, ht⟩ := h
  exact (Relation.ReflTransGen.single ht).tail (smcS_swap R ht)

lemma smcAct_ne {u v : L ⊕ U} (h : smcAct R (u, v)) : u ≠ v := by
  obtain ⟨_, h, _⟩ := h
  exact h

lemma smc_leaf {u v m : L ⊕ U} (h : smcAct R (u, v)) (hl : ∀ t, OriginalAdj R v t → t = m) :
    OriginalAdj R v m ∧ ∃ z, OriginalAdj R u z ∧ z ≠ m := by
  obtain ⟨⟨x, y⟩, -, hxy, hadj⟩ := h
  simp only at hxy hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hl _ h2; subst this; exact ⟨h2, x, h1, hxy⟩
  · have := hl _ h2; subst this; exact ⟨h2, y, h1, fun e => hxy e.symm⟩

lemma smc_reach {x y : L ⊕ U} (h : (smcG R).Reachable x y) : smcC R x y :=
  (SimpleGraph.reachable_iff_reflTransGen x y).1 h

lemma smc_reach' {x y : L ⊕ U} (h : smcC R x y) : (smcG R).Reachable x y :=
  (SimpleGraph.reachable_iff_reflTransGen x y).2 h

lemma smc_dist_step {c q : L ⊕ U} {n : ℕ} (hr : (smcG R).Reachable c q)
    (hd : (smcG R).dist c q = n + 1) :
    ∃ m, OriginalAdj R c m ∧ (smcG R).dist m q = n ∧ (smcG R).Reachable m q := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => rw [SimpleGraph.Walk.length_nil] at hp; omega
  | cons h p' =>
    refine ⟨_, h, ?_, p'.reachable⟩
    simp only [SimpleGraph.Walk.length_cons] at hp
    have h1 := SimpleGraph.dist_le p'
    obtain ⟨p2, hp2⟩ := (p'.reachable).exists_walk_length_eq_dist
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h p2)
    simp only [SimpleGraph.Walk.length_cons] at h2
    omega


lemma smc_fix (w q' : L ⊕ U) (hq' : smcAct R (w, q')) (hsq : q'.isLeft = w.isLeft) :
    ∀ n, ∀ c, (smcG R).dist c q' = n → c.isLeft = w.isLeft → smcAct R (w, c) →
      smcC R c q' → smcE R (w, c) (w, q') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hd hcs hc hcq
  have hr := smc_reach' R hcq
  have hwc := smcAct_ne R hc
  rcases n with _ | n
  · have : c = q' := hr.dist_eq_zero_iff.1 hd
    subst this; exact Relation.ReflTransGen.refl
  obtain ⟨m, hcm, hdm, hrm⟩ := smc_dist_step R hr hd
  rcases n with _ | n
  · have : m = q' := hrm.dist_eq_zero_iff.1 hdm
    subst this
    exact absurd (hcs.trans hsq.symm) (smc_ne R hcm)
  obtain ⟨c1, hmc1, hdc1, hrc1⟩ := smc_dist_step R hrm hdm
  have hc1s : c1.isLeft = w.isLeft := (smc_s2 R hcm hmc1).trans hcs
  by_cases hc1w : c1 = w
  · rw [hc1w] at hmc1 hdc1 hrc1
    rcases n with _ | n
    · have : w = q' := hrc1.dist_eq_zero_iff.1 hdc1
      exact absurd this (smcAct_ne R hq')
    obtain ⟨m2, hwm2, hdm2, hrm2⟩ := smc_dist_step R hrc1 hdc1
    rcases n with _ | n
    · have : m2 = q' := hrm2.dist_eq_zero_iff.1 hdm2
      subst this
      exact absurd hsq.symm (smc_ne R hwm2)
    obtain ⟨b, hm2b, hdb, hrb⟩ := smc_dist_step R hrm2 hdm2
    have hm2m : m2 ≠ m := by intro e; rw [e] at hdm2; omega
    have hbw : b ≠ w := by intro e; rw [e] at hdb; omega
    have s1 : smcS R (w, c) (m2, m) := ⟨hwc, hm2m, Or.inl ⟨hwm2, hcm⟩⟩
    have s2 : smcS R (m2, m) (b, w) := ⟨hm2m, hbw, Or.inl ⟨hm2b, hmc1⟩⟩
    have hA : smcAct R (b, w) := smcAct_of_step R s2
    have hA' : smcAct R (w, b) := smcAct_swap R hA
    have hbs : b.isLeft = w.isLeft := smc_s2 R hwm2 hm2b
    have := ih n (by omega) b hdb hbs hA' (smc_reach R hrb)
    exact ((Relation.ReflTransGen.single s1).tail s2).trans ((smcE_swap R hA).trans this)
  · have hwc1 : w ≠ c1 := fun e => hc1w e.symm
    have hc1c : c1 ≠ c := by intro e; rw [e] at hdc1; omega
    by_cases hlf : ∃ t, OriginalAdj R w t ∧ t ≠ m
    · obtain ⟨t, hwt, htm⟩ := hlf
      have s1 : smcS R (w, c) (t, m) := ⟨hwc, htm, Or.inl ⟨hwt, hcm⟩⟩
      have s2 : smcS R (t, m) (w, c1) := ⟨htm, hwc1, Or.inl ⟨smc_symm R hwt, hmc1⟩⟩
      have := ih n (by omega) c1 hdc1 hc1s (smcAct_of_step R s2) (smc_reach R hrc1)
      exact ((Relation.ReflTransGen.single s1).tail s2).trans this
    · push Not at hlf
      obtain ⟨hwm, c', hcc', hc'm⟩ := smc_leaf R (smcAct_swap R hc) hlf
      have hm' : ∃ m', OriginalAdj R c1 m' ∧ m' ≠ m := by
        rcases n with _ | k
        · have : c1 = q' := hrc1.dist_eq_zero_iff.1 hdc1
          subst this
          obtain ⟨-, z, hz, hzm⟩ := smc_leaf R (smcAct_swap R hq') hlf
          exact ⟨z, hz, hzm⟩
        · obtain ⟨m', h1, h2, -⟩ := smc_dist_step R hrc1 hdc1
          refine ⟨m', h1, ?_⟩
          intro e; rw [e] at h2; omega
      obtain ⟨m', hc1m', hm'm⟩ := hm'
      have s1 : smcS R (w, c) (m, c') := ⟨hwc, fun e => hc'm e.symm, Or.inl ⟨hwm, hcc'⟩⟩
      have s2 : smcS R (m, c') (c1, c) :=
        ⟨fun e => hc'm e.symm, hc1c, Or.inl ⟨hmc1, smc_symm R hcc'⟩⟩
      have s3 : smcS R (c1, c) (m', m) := ⟨hc1c, hm'm, Or.inl ⟨hc1m', hcm⟩⟩
      have s4 : smcS R (m', m) (c1, w) := ⟨hm'm, hc1w, Or.inl ⟨smc_symm R hc1m', smc_symm R hwm⟩⟩
      have hA : smcAct R (c1, w) := smcAct_of_step R s4
      have := ih n (by omega) c1 hdc1 hc1s (smcAct_swap R hA) (smc_reach R hrc1)
      exact ((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).trans
        ((smcE_swap R hA).trans this)


lemma smc_main (p' q' : L ⊕ U) (hq' : smcAct R (p', q')) (hsq : q'.isLeft = p'.isLeft)
    (p : L ⊕ U) (hp : smcC R p p') :
    ∀ q, q.isLeft = p.isLeft → smcAct R (p, q) → smcC R q q' → smcE R (p, q) (p', q') := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q hs hq hqq
    exact smc_fix R p' q' hq' hsq _ q rfl hs hq hqq
  | @head a c hac hcb ih =>
    intro q hs hq hqq
    by_cases ht : ∃ t, OriginalAdj R q t ∧ t ≠ c
    · obtain ⟨t, hqt, htc⟩ := ht
      have hst : smcS R (a, q) (c, t) := ⟨smcAct_ne R hq, fun e => htc e.symm, Or.inl ⟨hac, hqt⟩⟩
      exact Relation.ReflTransGen.head hst
        (ih t (smc_sp R hac hqt hs) (smcAct_of_step R hst)
          (Relation.ReflTransGen.head (smc_symm R hqt) hqq))
    · push Not at ht
      obtain ⟨hqc, z, haz, hzc⟩ := smc_leaf R hq ht
      have hst : smcS R (a, q) (c, z) := ⟨smcAct_ne R hq, fun e => hzc e.symm, Or.inr ⟨haz, hqc⟩⟩
      have hzq : smcC R z q :=
        Relation.ReflTransGen.head (smc_symm R haz)
          (Relation.ReflTransGen.head hac (Relation.ReflTransGen.single (smc_symm R hqc)))
      exact Relation.ReflTransGen.head hst
        (ih z (smc_sp R hqc haz hs.symm) (smcAct_of_step R hst) (hzq.trans hqq))

def smcSL (s t : (L ⊕ U) × (L ⊕ U)) : Prop :=
  (smcC R s.1 t.1 ∧ smcC R s.2 t.2) ∨ (smcC R s.1 t.2 ∧ smcC R s.2 t.1)

lemma smcSL_step {s t u : (L ⊕ U) × (L ⊕ U)} (h : smcSL R s t) (hs : smcS R t u) :
    smcSL R s u := by
  obtain ⟨-, -, h3 | h3⟩ := hs <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.tail h3.1, h2.tail h3.2⟩
  · exact Or.inr ⟨h1.tail h3.2, h2.tail h3.1⟩
  · exact Or.inr ⟨h1.tail h3.1, h2.tail h3.2⟩
  · exact Or.inl ⟨h1.tail h3.2, h2.tail h3.1⟩

lemma smc_SL_iff (a b : SameShore L U) : SameLabels R a b ↔ smcSL R (ends a) (ends b) := Iff.rfl

lemma smc_step_iff (a b : SameShore L U) : Step R a b ↔ smcS R (ends a) (ends b) := by
  rcases a with ⟨⟨x1, x2⟩, hx⟩ | ⟨⟨x1, x2⟩, hx⟩ <;>
    rcases b with ⟨⟨y1, y2⟩, hy⟩ | ⟨⟨y1, y2⟩, hy⟩ <;>
    simp only [Set.mem_ofPred_eq] at hx hy <;>
    simp [Step, smcS, ends, OriginalAdj, FitsMatching, hx, hy] <;> tauto

lemma smc_ends (a : SameShore L U) :
    (ends a).1 ≠ (ends a).2 ∧ (ends a).2.isLeft = (ends a).1.isLeft := by
  rcases a with ⟨⟨x1, x2⟩, hx⟩ | ⟨⟨x1, x2⟩, hx⟩
  · exact ⟨fun e => hx (Sum.inl_injective e), rfl⟩
  · exact ⟨fun e => hx (Sum.inr_injective e), rfl⟩

lemma smc_surj (u v : L ⊕ U) (h : u ≠ v) (hs : v.isLeft = u.isLeft) :
    ∃ a : SameShore L U, ends a = (u, v) := by
  rcases u with x | x <;> rcases v with y | y
  · exact ⟨Sum.inl ⟨(x, y), fun e => h (congrArg _ e)⟩, rfl⟩
  · simp at hs
  · simp at hs
  · exact ⟨Sum.inr ⟨(x, y), fun e => h (congrArg _ e)⟩, rfl⟩

lemma smc_inj (a b : SameShore L U) (h : ends a = ends b) : a = b := by
  rcases a with ⟨⟨x1, x2⟩, hx⟩ | ⟨⟨x1, x2⟩, hx⟩ <;>
    rcases b with ⟨⟨y1, y2⟩, hy⟩ | ⟨⟨y1, y2⟩, hy⟩ <;> simp_all [ends]

lemma smcS_side {s t : (L ⊕ U) × (L ⊕ U)} (h : smcS R s t) (hs : s.2.isLeft = s.1.isLeft) :
    t.2.isLeft = t.1.isLeft := by
  obtain ⟨-, -, h3 | h3⟩ := h
  · exact smc_sp R h3.1 h3.2 hs
  · exact smc_sp R h3.2 h3.1 hs.symm

lemma smc_transfer (a : SameShore L U) :
    ∀ t, smcE R (ends a) t → ∃ b, ends b = t ∧ Relation.ReflTransGen (Step R) a b := by
  intro t ht
  induction ht with
  | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
  | @tail t u _ hst ih =>
    obtain ⟨b, hb, hab⟩ := ih
    have hside : u.2.isLeft = u.1.isLeft := smcS_side R hst (hb ▸ (smc_ends b).2)
    obtain ⟨b', hb'⟩ := smc_surj u.1 u.2 hst.2.1 hside
    refine ⟨b', hb', hab.tail ?_⟩
    rw [smc_step_iff, hb, hb']
    exact hst

end SMCsec

theorem solution {L U : Type*} (R : L → U → Prop) (a b : SameShore L U)
    (ha : Matchable R a) (hb : Matchable R b) :
    Relation.ReflTransGen (Step R) a b ↔ SameLabels R a b := by
  constructor
  · intro h
    clear ha hb
    induction h with
    | refl => exact Or.inl ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ hst ih =>
      rw [smc_SL_iff] at ih ⊢
      exact smcSL_step R ih ((smc_step_iff R _ _).1 hst)
  · intro h
    rw [smc_SL_iff] at h
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    have hA : smcAct R ((ends a).1, (ends a).2) := ⟨_, (smc_step_iff R _ _).1 ha'⟩
    have hB : smcAct R ((ends b).1, (ends b).2) := ⟨_, (smc_step_iff R _ _).1 hb'⟩
    have hsa := (smc_ends a).2
    have hsb := (smc_ends b).2
    have hE : smcE R (ends a) (ends b) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact smc_main R _ _ hB hsb _ h1 _ hsa hA h2
      · have hB' := smcAct_swap R hB
        have := smc_main R (ends b).2 (ends b).1 hB' hsb.symm _ h1 _ hsa hA h2
        exact this.trans (smcE_swap R hB')
    obtain ⟨c, hc, hac⟩ := smc_transfer R a _ hE
    rwa [smc_inj c b hc] at hac
