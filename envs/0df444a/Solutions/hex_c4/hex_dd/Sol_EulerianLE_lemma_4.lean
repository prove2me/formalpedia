-- Prove2me | solution 1 for EulerianLE.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T00:41:37.239118+00:00
-- url     : https://prove2.me/submissions/cd7237a6-1f1a-40a4-88b4-220676ca0be5

import Mathlib
import Definitions.hex_7f.hex_0b.Def_EulerianLE_SameCircuit

namespace EulerianLE

section Pairing

private lemma flatMap_nodup {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π) :
    (π.flatMap fun a => [a.1, a.2]).Nodup :=
  hπ.nodup_iff.2 (List.nodup_finRange deg)

private lemma mem_flatMap_of_mem {deg : ℕ} {π : Pairs deg} {x : Fin deg × Fin deg}
    (hx : x ∈ π) : x.1 ∈ π.flatMap (fun a => [a.1, a.2]) ∧ x.2 ∈ π.flatMap (fun a => [a.1, a.2]) := by
  constructor <;> exact List.mem_flatMap.2 ⟨x, hx, by simp⟩

private lemma pair_ne {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π) {x : Fin deg × Fin deg}
    (hx : x ∈ π) : x.1 ≠ x.2 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false] at hnd
  exact hnd.2.1.1.1

private lemma disjoint_of_mem_ne {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {x y : Fin deg × Fin deg} (hx : x ∈ π) (hy : y ∈ π) (hxy : x ≠ y) :
    x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have hy' : y ∈ l₁ ∨ y ∈ l₂ := by
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with h | rfl | h
    · exact Or.inl h
    · exact absurd rfl hxy.symm
    · exact Or.inr h
  simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
  rcases hy' with h | h
  · have hy1 : y.1 ∈ l₁.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hy2 : y.2 ∈ l₁.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hdisj := hnd.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; exact hdisj y.1 hy1 x.1 (by simp) he.symm
    · intro he; exact hdisj y.2 hy2 x.1 (by simp) he.symm
    · intro he; exact hdisj y.1 hy1 x.2 (by simp) he.symm
    · intro he; exact hdisj y.2 hy2 x.2 (by simp) he.symm
  · have hy1 : y.1 ∈ l₂.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hy2 : y.2 ∈ l₂.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hdisj := hnd.2.1.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; exact hdisj x.1 (by simp) y.1 hy1 he
    · intro he; exact hdisj x.1 (by simp) y.2 hy2 he
    · intro he; exact hdisj x.2 (by simp) y.1 hy1 he
    · intro he; exact hdisj x.2 (by simp) y.2 hy2 he

private lemma otherEnd_fst {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {x : Fin deg × Fin deg} (hx : x ∈ π) : otherEnd π x.1 = some x.2 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  unfold otherEnd
  rw [List.findSome?_append]
  have hnone : l₁.findSome? (fun a => if a.1 = x.1 then some a.2 else if a.2 = x.1 then some a.1 else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro a ha
    have ha' : a ∈ l₁ ++ x :: l₂ := List.mem_append_left _ ha
    have hne : a ≠ x := by
      rintro rfl
      simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2 a.1 (List.mem_flatMap.2 ⟨a, ha, by simp⟩) a.1 (by simp) rfl
    have hd := disjoint_of_mem_ne hπ ha' hx hne
    simp [hd.1, hd.2.2.1]
  rw [hnone, Option.none_or]
  simp

private lemma otherEnd_snd {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {x : Fin deg × Fin deg} (hx : x ∈ π) : otherEnd π x.2 = some x.1 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  unfold otherEnd
  rw [List.findSome?_append]
  have hnone : l₁.findSome? (fun a => if a.1 = x.2 then some a.2 else if a.2 = x.2 then some a.1 else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro a ha
    have ha' : a ∈ l₁ ++ x :: l₂ := List.mem_append_left _ ha
    have hne : a ≠ x := by
      rintro rfl
      simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2 a.1 (List.mem_flatMap.2 ⟨a, ha, by simp⟩) a.1 (by simp) rfl
    have hd := disjoint_of_mem_ne hπ ha' hx hne
    simp [hd.2.1, hd.2.2.2]
  rw [hnone, Option.none_or]
  have hne := pair_ne hπ hx
  simp [hne]

private lemma exists_pair_of_pairing {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π) (i : Fin deg) :
    ∃ x ∈ π, x.1 = i ∨ x.2 = i := by
  have hi : i ∈ π.flatMap (fun a => [a.1, a.2]) := hπ.mem_iff.2 (List.mem_finRange i)
  obtain ⟨x, hx, hxi⟩ := List.mem_flatMap.1 hi
  exact ⟨x, hx, by simpa [eq_comm] using hxi⟩

private lemma partner_involutive {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) : Function.Involutive (partner pp) := by
  intro ⟨u, i⟩
  obtain ⟨x, hx, rfl | rfl⟩ := exists_pair_of_pairing (hpp u) i
  · unfold partner
    rw [otherEnd_fst (hpp u) hx]
    dsimp
    rw [otherEnd_snd (hpp u) hx]
  · unfold partner
    rw [otherEnd_snd (hpp u) hx]
    dsimp
    rw [otherEnd_fst (hpp u) hx]

private lemma partner_ne {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) (p : G.Port) : partner pp p ≠ p := by
  rcases p with ⟨u, i⟩
  obtain ⟨x, hx, rfl | rfl⟩ := exists_pair_of_pairing (hpp u) i
  · simp only [partner, otherEnd_fst (hpp u) hx, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    exact (pair_ne (hpp u) hx).symm
  · simp only [partner, otherEnd_snd (hpp u) hx, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    exact pair_ne (hpp u) hx

private lemma isPairing_splice {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {a b : Fin deg × Fin deg} (ha : a ∈ π) (hb : b ∈ π) (hab : a ≠ b) :
    IsPairing (splice π a b) := by
  have hb' : b ∈ π.erase a := (List.mem_erase_of_ne hab.symm).2 hb
  have hp1 : π.Perm (a :: π.erase a) := List.perm_cons_erase ha
  have hp2 : (π.erase a).Perm (b :: (π.erase a).erase b) := List.perm_cons_erase hb'
  have hp : π.Perm (a :: b :: (π.erase a).erase b) := hp1.trans (hp2.cons a)
  have hf : (π.flatMap fun x => [x.1, x.2]).Perm
      ((a :: b :: (π.erase a).erase b).flatMap fun x => [x.1, x.2]) :=
    hp.flatMap fun _ _ => List.Perm.refl _
  have hsf : ((splice π a b).flatMap fun x => [x.1, x.2]).Perm
      ((a :: b :: (π.erase a).erase b).flatMap fun x => [x.1, x.2]) := by
    unfold splice
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h4 : [a.1, b.2, b.1, a.2].Perm [a.1, a.2, b.1, b.2] := by
      refine List.Perm.cons a.1 ?_
      exact (List.Perm.swap b.1 b.2 [a.2]).trans
        ((List.Perm.cons b.1 (List.Perm.swap a.2 b.2 [])).trans
          (List.Perm.swap a.2 b.1 [b.2]))
    exact (List.perm_append_comm).trans (h4.append_right _)
  exact (hsf.trans hf.symm).trans hπ

private lemma partner_splice_eq {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) {v : G.V} {a b : Fin (G.deg v) × Fin (G.deg v)}
    (ha : a ∈ pp v) (hb : b ∈ pp v) (hab : a ≠ b) :
    let pp' := Function.update pp v (splice (pp v) a b)
    partner pp' ⟨v, a.1⟩ = ⟨v, b.2⟩ ∧
    partner pp' ⟨v, b.2⟩ = ⟨v, a.1⟩ ∧
    partner pp' ⟨v, b.1⟩ = ⟨v, a.2⟩ ∧
    partner pp' ⟨v, a.2⟩ = ⟨v, b.1⟩ ∧
    ∀ p : G.Port, p ≠ ⟨v, a.1⟩ → p ≠ ⟨v, a.2⟩ → p ≠ ⟨v, b.1⟩ → p ≠ ⟨v, b.2⟩ →
      partner pp' p = partner pp p := by
  intro pp'
  have hsp : IsPairing (splice (pp v) a b) := isPairing_splice (hpp v) ha hb hab
  have h1 : (a.1, b.2) ∈ splice (pp v) a b := by simp [splice]
  have h2 : (b.1, a.2) ∈ splice (pp v) a b := by simp [splice]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [partner, pp', otherEnd_fst hsp h1]
  · simp [partner, pp', otherEnd_snd hsp h1]
  · simp [partner, pp', otherEnd_fst hsp h2]
  · simp [partner, pp', otherEnd_snd hsp h2]
  · intro ⟨u, i⟩ hna1 hna2 hnb1 hnb2
    by_cases huv : u = v
    · subst huv
      obtain ⟨x, hx, hxi⟩ := exists_pair_of_pairing (hpp u) i
      have hxa : x ≠ a := by
        rintro rfl
        rcases hxi with rfl | rfl
        · exact hna1 rfl
        · exact hna2 rfl
      have hxb : x ≠ b := by
        rintro rfl
        rcases hxi with rfl | rfl
        · exact hnb1 rfl
        · exact hnb2 rfl
      have hx' : x ∈ splice (pp u) a b := by
        simp only [splice, List.mem_append]
        exact Or.inl ((List.mem_erase_of_ne hxb).2 ((List.mem_erase_of_ne hxa).2 hx))
      rcases hxi with rfl | rfl
      · simp [partner, pp', otherEnd_fst hsp hx', otherEnd_fst (hpp u) hx]
      · simp [partner, pp', otherEnd_snd hsp hx', otherEnd_snd (hpp u) hx]
    · simp [partner, pp', Function.update_of_ne huv]

end Pairing

section Orbit

private lemma nextOut_bijective {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) : Function.Bijective (nextOut pp) :=
  (partner_involutive hpp).bijective.comp G.link_involutive.bijective

private lemma nextOut_link_nextOut {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) (x : G.Port) :
    nextOut pp (G.link (nextOut pp x)) = G.link x := by
  rw [nextOut, nextOut, G.link_involutive, partner_involutive hpp]

private lemma iterate_link_iterate {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) (x : G.Port) :
    ∀ k : ℕ, (nextOut pp)^[k] (G.link ((nextOut pp)^[k] x)) = G.link x
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        nextOut_link_nextOut hpp, iterate_link_iterate hpp x k]

private lemma link_not_mem_cwOrbit {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) (x : G.Port) :
    G.link x ∉ cwOrbit pp x := by
  rintro ⟨n, hn⟩
  have hinj : ∀ k, Function.Injective ((nextOut pp)^[k]) :=
    fun k => (nextOut_bijective hpp).injective.iterate k
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (nextOut pp)^[k] (G.link ((nextOut pp)^[k] x)) = (nextOut pp)^[k] ((nextOut pp)^[k] x) := by
      rw [iterate_link_iterate hpp x k, ← hn, ← Function.iterate_add_apply, two_mul]
    exact G.link_ne _ (hinj k h1)
  · have h1 : (nextOut pp)^[k] (G.link ((nextOut pp)^[k] x)) =
        (nextOut pp)^[k] (nextOut pp ((nextOut pp)^[k] x)) := by
      rw [iterate_link_iterate hpp x k, ← hn, ← Function.iterate_succ_apply,
        ← Function.iterate_add_apply]
      congr 1; omega
    have h2 : G.link ((nextOut pp)^[k] x) = partner pp (G.link ((nextOut pp)^[k] x)) :=
      hinj k h1
    exact partner_ne hpp _ h2.symm

private lemma sameCircuit_of_mem_cwOrbit {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    {o p : G.Port} (h : p ∈ cwOrbit pp o) : SameCircuit pp o p := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact Relation.EqvGen.refl o
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr rfl)))

private lemma mem_cwOrbit_of_nextOut {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) {o p : G.Port} (h : nextOut pp p = o) :
    p ∈ cwOrbit pp o := by
  have hbij := nextOut_bijective hpp
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (nextOut pp)^[k] p)
  have haux : ∀ a b, a < b → (nextOut pp)^[a] p = (nextOut pp)^[b] p → p ∈ cwOrbit pp o := by
    intro a b hab hEq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : (nextOut pp)^[a] p = (nextOut pp)^[a] ((nextOut pp)^[k + 1] p) := by
      rw [hEq, ← Function.iterate_add_apply]
      rw [show a + k + 1 = a + (k + 1) by omega]
    have h2 : p = (nextOut pp)^[k + 1] p := (hbij.injective.iterate a) h1
    refine ⟨k, ?_⟩
    rw [← h, ← Function.iterate_succ_apply, ← h2]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact haux m n hlt heq
  · exact haux n m hgt heq.symm

private lemma cwOrbit_eq_range_of_period {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    {o : G.Port} {k : ℕ} (hk : (nextOut pp)^[k + 1] o = o) :
    ∀ x ∈ cwOrbit pp o, ∃ i ≤ k, (nextOut pp)^[i] o = x := by
  rintro x ⟨n, rfl⟩
  refine ⟨n % (k + 1), Nat.lt_succ_iff.1 (Nat.mod_lt n (Nat.succ_pos k)), ?_⟩
  have hper : ∀ q : ℕ, (nextOut pp)^[q * (k + 1)] o = o := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hk, ih]
  calc (nextOut pp)^[n % (k + 1)] o
      = (nextOut pp)^[n % (k + 1)] ((nextOut pp)^[(n / (k + 1)) * (k + 1)] o) := by
          rw [hper]
    _ = (nextOut pp)^[n % (k + 1) + (n / (k + 1)) * (k + 1)] o := by
          rw [← Function.iterate_add_apply]
    _ = (nextOut pp)^[n] o := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]

end Orbit

end EulerianLE

open EulerianLE

theorem solution (G : Network) (pp : ∀ v, Pairs (G.deg v)) (hpp : ∀ v, IsPairing (pp v)) (v : G.V)
    (a b : Fin (G.deg v) × Fin (G.deg v)) (ha : a ∈ pp v) (hb : b ∈ pp v)
    (hdist : ¬ SameCircuit pp ⟨v, a.1⟩ ⟨v, b.1⟩) :
    (∀ p q, SameCircuit (Function.update pp v (splice (pp v) a b)) p q ↔
        (SameCircuit pp p q ∨
          ((SameCircuit pp p ⟨v, a.1⟩ ∨ SameCircuit pp p ⟨v, b.1⟩) ∧
            (SameCircuit pp q ⟨v, a.1⟩ ∨ SameCircuit pp q ⟨v, b.1⟩)))) ∧
    cwOrbit (Function.update pp v (splice (pp v) a b)) ⟨v, a.2⟩ =
      cwOrbit pp ⟨v, a.2⟩ ∪ cwOrbit pp ⟨v, b.2⟩ := by
  set pp' := Function.update pp v (splice (pp v) a b)
  set A₁ : G.Port := ⟨v, a.1⟩
  set A₂ : G.Port := ⟨v, a.2⟩
  set B₁ : G.Port := ⟨v, b.1⟩
  set B₂ : G.Port := ⟨v, b.2⟩
  have hab : a ≠ b := fun h => hdist (by subst h; exact Relation.EqvGen.refl A₁)
  have hpA1 : partner pp A₁ = A₂ := by simp [partner, A₁, A₂, otherEnd_fst (hpp v) ha]
  have hpA2 : partner pp A₂ = A₁ := by simp [partner, A₁, A₂, otherEnd_snd (hpp v) ha]
  have hpB1 : partner pp B₁ = B₂ := by simp [partner, B₁, B₂, otherEnd_fst (hpp v) hb]
  have hpB2 : partner pp B₂ = B₁ := by simp [partner, B₁, B₂, otherEnd_snd (hpp v) hb]
  obtain ⟨hp'A1, hp'B2, hp'B1, hp'A2, hp'other⟩ := partner_splice_eq hpp ha hb hab
  have hscA : SameCircuit pp A₁ A₂ := Relation.EqvGen.rel _ _ (Or.inr hpA1.symm)
  have hscB : SameCircuit pp B₁ B₂ := Relation.EqvGen.rel _ _ (Or.inr hpB1.symm)
  set pA : G.Port := G.link A₁
  set pB : G.Port := G.link B₁
  set qA : G.Port := G.link A₂
  set qB : G.Port := G.link B₂
  have hf_pA : nextOut pp pA = A₂ := by rw [nextOut, G.link_involutive A₁]; exact hpA1
  have hf_pB : nextOut pp pB = B₂ := by rw [nextOut, G.link_involutive B₁]; exact hpB1
  have hf'_pA : nextOut pp' pA = B₂ := by rw [nextOut, G.link_involutive A₁]; exact hp'A1
  have hf'_pB : nextOut pp' pB = A₂ := by rw [nextOut, G.link_involutive B₁]; exact hp'B1
  have hf'_eq : ∀ x : G.Port, x ≠ pA → x ≠ pB → x ≠ qA → x ≠ qB → nextOut pp' x = nextOut pp x := by
    intro x h1 h2 h3 h4
    unfold nextOut
    apply hp'other
    · intro h; exact h1 (show x = G.link ⟨v, a.1⟩ by rw [← h, G.link_involutive])
    · intro h; exact h3 (show x = G.link ⟨v, a.2⟩ by rw [← h, G.link_involutive])
    · intro h; exact h2 (show x = G.link ⟨v, b.1⟩ by rw [← h, G.link_involutive])
    · intro h; exact h4 (show x = G.link ⟨v, b.2⟩ by rw [← h, G.link_involutive])
  -- pA ∈ cwOrbit pp A₂ and pB ∈ cwOrbit pp B₂
  have hpA_mem : pA ∈ cwOrbit pp A₂ := mem_cwOrbit_of_nextOut hpp hf_pA
  have hpB_mem : pB ∈ cwOrbit pp B₂ := mem_cwOrbit_of_nextOut hpp hf_pB
  -- No element of cwOrbit pp A₂ is pB, qA, or qB
  have hA_avoid : ∀ x ∈ cwOrbit pp A₂, x ≠ pB ∧ x ≠ qA ∧ x ≠ qB := by
    intro x hx
    have hsc : SameCircuit pp A₂ x := sameCircuit_of_mem_cwOrbit hx
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hdist (Relation.EqvGen.trans _ _ _ hscA
        (Relation.EqvGen.trans _ _ _ hsc (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))))
    · rintro rfl
      exact link_not_mem_cwOrbit hpp A₂ hx
    · rintro rfl
      exact hdist (Relation.EqvGen.trans _ _ _ hscA
        (Relation.EqvGen.trans _ _ _ hsc
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
            (Relation.EqvGen.symm _ _ hscB))))
  have hB_avoid : ∀ x ∈ cwOrbit pp B₂, x ≠ pA ∧ x ≠ qA ∧ x ≠ qB := by
    intro x hx
    have hsc : SameCircuit pp B₂ x := sameCircuit_of_mem_cwOrbit hx
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hdist (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hscB
        (Relation.EqvGen.trans _ _ _ hsc (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))))
    · rintro rfl
      exact hdist (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hscB
        (Relation.EqvGen.trans _ _ _ hsc
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
            (Relation.EqvGen.symm _ _ hscA)))))
    · rintro rfl
      exact link_not_mem_cwOrbit hpp B₂ hx
  -- Choose minimal kA with (nextOut pp)^[kA] A₂ = pA, and minimal kB with (nextOut pp)^[kB] B₂ = pB
  classical
  let kA := Nat.find hpA_mem
  have hkA_eq : (nextOut pp)^[kA] A₂ = pA := Nat.find_spec hpA_mem
  have hkA_min : ∀ i < kA, (nextOut pp)^[i] A₂ ≠ pA := fun i hi => Nat.find_min hpA_mem hi
  let kB := Nat.find hpB_mem
  have hkB_eq : (nextOut pp)^[kB] B₂ = pB := Nat.find_spec hpB_mem
  have hkB_min : ∀ j < kB, (nextOut pp)^[j] B₂ ≠ pB := fun j hj => Nat.find_min hpB_mem hj
  -- Match iterates of nextOut pp' with nextOut pp up to kA on A₂ and kB on B₂
  have hiterA : ∀ i ≤ kA, (nextOut pp')^[i] A₂ = (nextOut pp)^[i] A₂ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
        have hmem : (nextOut pp)^[i] A₂ ∈ cwOrbit pp A₂ := ⟨i, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hA_avoid _ hmem
        exact hf'_eq _ (hkA_min i (Nat.lt_of_succ_le hi)) h1 h2 h3
  have hiterB : ∀ j ≤ kB, (nextOut pp')^[j] B₂ = (nextOut pp)^[j] B₂ := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
        have hmem : (nextOut pp)^[j] B₂ ∈ cwOrbit pp B₂ := ⟨j, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hB_avoid _ hmem
        exact hf'_eq _ h1 (hkB_min j (Nat.lt_of_succ_le hj)) h2 h3
  have hstepA : (nextOut pp')^[kA + 1] A₂ = B₂ := by
    rw [Function.iterate_succ_apply', hiterA kA le_rfl, hkA_eq, hf'_pA]
  have hstepB : (nextOut pp')^[kB + 1] B₂ = A₂ := by
    rw [Function.iterate_succ_apply', hiterB kB le_rfl, hkB_eq, hf'_pB]
  have hperA : (nextOut pp)^[kA + 1] A₂ = A₂ := by
    rw [Function.iterate_succ_apply', hkA_eq, hf_pA]
  have hperB : (nextOut pp)^[kB + 1] B₂ = B₂ := by
    rw [Function.iterate_succ_apply', hkB_eq, hf_pB]
  have hper' : (nextOut pp')^[kA + 1 + (kB + 1)] A₂ = A₂ := by
    rw [Nat.add_comm, Function.iterate_add_apply, hstepA, hstepB]
  -- Prove Part 2: cwOrbit pp' A₂ = cwOrbit pp A₂ ∪ cwOrbit pp B₂
  have hOrbit : cwOrbit pp' A₂ = cwOrbit pp A₂ ∪ cwOrbit pp B₂ := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm, rfl⟩ := cwOrbit_eq_range_of_period (k := kA + 1 + kB)
        (by simpa [Nat.add_assoc] using hper') x hx
      by_cases hle : m ≤ kA
      · exact Or.inl ⟨m, (hiterA m hle).symm⟩
      · have hge : kA + 1 ≤ m := Nat.succ_le_of_lt (not_le.1 hle)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
        have hj : j ≤ kB := by omega
        refine Or.inr ⟨j, ?_⟩
        rw [Nat.add_comm (kA + 1) j, Function.iterate_add_apply, hstepA, hiterB j hj]
    · rintro (hx | hx)
      · obtain ⟨i, hi, rfl⟩ := cwOrbit_eq_range_of_period hperA x hx
        exact ⟨i, hiterA i hi⟩
      · obtain ⟨j, hj, rfl⟩ := cwOrbit_eq_range_of_period hperB x hx
        refine ⟨j + (kA + 1), ?_⟩
        rw [Function.iterate_add_apply, hstepA, hiterB j hj]
  -- Prove Part 1: SameCircuit pp' p q ↔ ...
  refine ⟨?_, hOrbit⟩
  have hsc'_A2_pA : SameCircuit pp' A₂ pA :=
    sameCircuit_of_mem_cwOrbit (hOrbit.symm ▸ Or.inl hpA_mem)
  have hsc'_A2_A1 : SameCircuit pp' A₂ A₁ :=
    Relation.EqvGen.trans _ _ _ hsc'_A2_pA
      (Relation.EqvGen.rel _ _ (Or.inl (G.link_involutive A₁).symm))
  have hsc'_A1_B2 : SameCircuit pp' A₁ B₂ := Relation.EqvGen.rel _ _ (Or.inr hp'A1.symm)
  have hsc'_A2_B1 : SameCircuit pp' A₂ B₁ := Relation.EqvGen.rel _ _ (Or.inr hp'A2.symm)
  have hsc'_A1_B1 : SameCircuit pp' A₁ B₁ :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsc'_A2_A1) hsc'_A2_B1
  have hsc'_B1_B2 : SameCircuit pp' B₁ B₂ :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsc'_A1_B1) hsc'_A1_B2
  have hmono : ∀ p q, SameCircuit pp p q → SameCircuit pp' p q := by
    intro p q h
    induction h with
    | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · by_cases h1 : x = A₁
          · subst h1; rw [hpA1]; exact Relation.EqvGen.symm _ _ hsc'_A2_A1
          · by_cases h2 : x = A₂
            · subst h2; rw [hpA2]; exact hsc'_A2_A1
            · by_cases h3 : x = B₁
              · subst h3; rw [hpB1]; exact hsc'_B1_B2
              · by_cases h4 : x = B₂
                · subst h4; rw [hpB2]; exact Relation.EqvGen.symm _ _ hsc'_B1_B2
                · rw [← hp'other x h1 h2 h3 h4]
                  exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  intro p q
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl rfl))
        · by_cases h1 : x = A₁
          · subst h1; rw [hp'A1]
            exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.symm _ _ hscB)⟩
          · by_cases h2 : x = A₂
            · subst h2; rw [hp'A2]
              exact Or.inr ⟨Or.inl (Relation.EqvGen.symm _ _ hscA), Or.inr (Relation.EqvGen.refl _)⟩
            · by_cases h3 : x = B₁
              · subst h3; rw [hp'B1]
                exact Or.inr ⟨Or.inr (Relation.EqvGen.refl _), Or.inl (Relation.EqvGen.symm _ _ hscA)⟩
              · by_cases h4 : x = B₂
                · subst h4; rw [hp'B2]
                  exact Or.inr ⟨Or.inr (Relation.EqvGen.symm _ _ hscB), Or.inl (Relation.EqvGen.refl _)⟩
                · rw [hp'other x h1 h2 h3 h4]
                  exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr rfl))
    | refl x => exact Or.inl (Relation.EqvGen.refl x)
    | symm x y _ ih =>
        rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨hx, hy1⟩ <;> rcases ih2 with h2 | ⟨hy2, hz⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr ⟨hy2.elim
            (fun hy => Or.inl (Relation.EqvGen.trans _ _ _ h1 hy))
            (fun hy => Or.inr (Relation.EqvGen.trans _ _ _ h1 hy)), hz⟩
        · exact Or.inr ⟨hx, hy1.elim
            (fun hy => Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hy))
            (fun hy => Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hy))⟩
        · exact Or.inr ⟨hx, hz⟩
  · rintro (h | ⟨hp, hq⟩)
    · exact hmono p q h
    · have hp' : SameCircuit pp' p A₁ := by
        rcases hp with hp | hp
        · exact hmono p A₁ hp
        · exact Relation.EqvGen.trans _ _ _ (hmono p B₁ hp) (Relation.EqvGen.symm _ _ hsc'_A1_B1)
      have hq' : SameCircuit pp' q A₁ := by
        rcases hq with hq | hq
        · exact hmono q A₁ hq
        · exact Relation.EqvGen.trans _ _ _ (hmono q B₁ hq) (Relation.EqvGen.symm _ _ hsc'_A1_B1)
      exact Relation.EqvGen.trans _ _ _ hp' (Relation.EqvGen.symm _ _ hq')

