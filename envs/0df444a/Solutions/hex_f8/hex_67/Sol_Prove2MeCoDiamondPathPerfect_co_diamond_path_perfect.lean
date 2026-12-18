-- Prove2me | solution 1 for Prove2MeCoDiamondPathPerfect.co_diamond_path_perfect
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:16:32.851342+00:00
-- url     : https://prove2.me/submissions/f3526cf6-e6bc-45a4-b8b1-6b39abfd45ee

import Definitions.hex_c9.hex_56.Def_Prove2MeCoDiamondPathPerfect

open SimpleGraph Prove2MeCoDiamondPathPerfect

namespace CoDiamondPath

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

private lemma free_induce (h : ¬ Induces G coDiamond) (S : Set V) :
    ¬ Induces (G.induce S) coDiamond := by
  rintro ⟨f, hf⟩
  exact h ⟨f.trans (Function.Embedding.subtype _), hf⟩

-- A nonedge cannot have two adjacent common nonneighbors distinct from its ends.
private lemma forbidden (h : ¬ Induces G coDiamond) {a b c d : V}
    (hab : G.Adj a b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ac : ¬ G.Adj a c) (ad : ¬ G.Adj a d) (bc : ¬ G.Adj b c) (bd : ¬ G.Adj b d)
    (cd : ¬ G.Adj c d) : False := by
  let f : Fin 4 → V := ![a, b, c, d]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hab.ne, hab.ne.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm,
        hbd, hbd.symm, hcd, hcd.symm]
  have ca : ¬ G.Adj c a := fun e => ac e.symm
  have da : ¬ G.Adj d a := fun e => ad e.symm
  have cb : ¬ G.Adj c b := fun e => bc e.symm
  have db : ¬ G.Adj d b := fun e => bd e.symm
  have dc : ¬ G.Adj d c := fun e => cd e.symm
  apply h
  refine ⟨⟨f, inj⟩, ?_⟩
  intro i j
  change G.Adj (f i) (f j) ↔ coDiamond i j
  fin_cases i <;> fin_cases j <;>
    simp [f, coDiamond, hab, hab.symm, ac, ad, bc, bd, cd, ca, da, cb, db, dc]

private def Critical (G : SimpleGraph V) (n : ℕ) : Prop :=
  ¬ G.Colorable n ∧ ∀ T : Set V, T ≠ Set.univ → (G.induce T).Colorable n

private lemma critical_part [Finite V] (hn : ¬ G.Colorable n) :
    ∃ S : Set V, Critical (G.induce S) n := by
  classical
  let K := {S : Set V | ¬ (G.induce S).Colorable n}
  have hK : K.Nonempty :=
    ⟨Set.univ, fun hc => hn (hc.of_hom (induceUnivIso G).symm.toHom)⟩
  obtain ⟨S, hS, hmin⟩ := (Set.toFinite K).exists_minimal hK
  refine ⟨S, hS, ?_⟩
  intro T ht
  have hc : (G.induce (Subtype.val '' T)).Colorable n := by
    by_contra hn'
    have hs : S ⊆ Subtype.val '' T := hmin hn' (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    apply ht
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy, he⟩ := hs x.property
    exact (Subtype.ext he : y = x) ▸ hy
  exact hc.of_hom ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} e => e⟩

private lemma across (hc : Critical G n) {S : Set V} (hs : S.Nonempty) (ht : S ≠ Set.univ) :
    ∃ z ∉ S, ∃ t ∈ S, G.Adj z t := by
  classical
  by_contra! cut
  obtain ⟨x, hx⟩ := hs
  obtain ⟨a⟩ := hc.2 S ht
  obtain ⟨b⟩ := hc.2 Sᶜ (fun he => (show x ∈ Sᶜ from he.symm ▸ Set.mem_univ x) hx)
  apply hc.1
  refine ⟨Coloring.mk (fun v => if h : v ∈ S then a ⟨v, h⟩ else b ⟨v, h⟩) ?_⟩
  intro v w e
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
  · simp only [dif_pos hv, dif_pos hw]
    exact a.valid e
  · exact (cut w hw v hv e.symm).elim
  · exact (cut v hv w hw e).elim
  · simp only [dif_neg hv, dif_neg hw]
    exact b.valid e

-- If all neighbors of z saw x, a coloring after deleting z could give z the color of x.
private lemma witness (hc : Critical G n) {z x : V} (hx : x ≠ z) :
    ∃ t, G.Adj z t ∧ ¬ G.Adj t x := by
  classical
  by_contra! h
  let S := {v | v ≠ z}
  have hs : S ≠ Set.univ := fun e => (show z ∈ S from e.symm ▸ Set.mem_univ z) rfl
  let f : V → S := fun v => if hv : v = z then ⟨x, hx⟩ else ⟨v, hv⟩
  apply hc.1
  refine (hc.2 S hs).of_hom ⟨f, ?_⟩
  intro v w e
  change G.Adj (f v).val (f w).val
  by_cases hv : v = z
  · subst v
    simp only [f, dif_pos rfl, dif_neg e.ne.symm]
    exact (h w e).symm
  · by_cases hw : w = z
    · subst w
      simp only [f, dif_neg hv, dif_pos rfl]
      exact h v e.symm
    · simpa only [f, dif_neg hv, dif_neg hw] using e

private def Blocked (G : SimpleGraph V) (p : List V) (z : V) : Prop :=
  ∀ q : List V, q.Perm (z :: p) → q.IsChain G.Adj → False

private lemma rev_chain {p : List V} (hp : p.IsChain G.Adj) : p.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm)

private lemma endpoints {p : List V} {u v z : V} (hp : p.IsChain G.Adj)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hz : Blocked G p z) :
    ¬ G.Adj z u ∧ ¬ G.Adj z v := by
  constructor
  · intro e
    exact hz _ (List.Perm.refl _) (hp.cons (by simp [hu, e]))
  · intro e
    exact hz _ ((List.reverse_perm p).cons z) ((rev_chain hp).cons (by simp [hv, e]))

-- Cut the path just after t. Either end of the suffix could be joined to the
-- start of the reversed prefix if that edge existed, giving a longer path from z.
private lemma rotate_at_neighbor {p : List V} {u v z t : V} (hp : p.IsChain G.Adj)
    (hd : p.Nodup) (hu : p.head? = some u) (hv : p.getLast? = some v)
    (hz : Blocked G p z) (ht : t ∈ p) (e : G.Adj z t) :
    u ≠ v ∧ ¬ G.Adj u v ∧ ∃ b A B, p = A ++ b :: B ∧ A.getLast? = some t ∧
      b ≠ u ∧ ¬ G.Adj z b ∧ ¬ G.Adj u b := by
  obtain ⟨l, r, he⟩ := List.append_of_mem ht
  let A := l ++ [t]
  have hs : p = A ++ r := by simp [A, he]
  have ha : A.getLast? = some t := by simp [A]
  have hau : A.head? = some u := by
    rwa [hs, List.head?_append_of_ne_nil _ (by simp [A])] at hu
  have huA : u ∈ A := List.mem_of_mem_head? hau
  cases r with
  | nil =>
    have tv : t = v := Option.some.inj (ha.symm.trans (by simpa [hs] using hv))
    exact ((endpoints hp hu hv hz).2 (tv ▸ e)).elim
  | cons b B =>
    have hvB : (b :: B).getLast? = some v := by
      rwa [hs, List.getLast?_append_cons] at hv
    have hd' : (A ++ b :: B).Nodup := hs ▸ hd
    have huB : u ∉ b :: B := hd'.disjoint huA
    have hp' : (A ++ b :: B).IsChain G.Adj := hs ▸ hp
    have hA := hp'.left_of_append
    have hB := hp'.right_of_append
    have turn : ∀ (C : List V) (y : V), C.Perm (b :: B) → C.IsChain G.Adj →
        C.head? = some y → ¬ G.Adj u y := by
      intro C y hc hC hy huy
      apply hz (z :: (A.reverse ++ C))
      · rw [hs]
        exact ((List.reverse_perm A).append hc).cons _
      · have hrev : A.reverse ≠ [] := by simp [A]
        exact ((rev_chain hA).append hC (by simp [hau, hy, huy])).cons
          (by rw [List.head?_append_of_ne_nil _ hrev]; simp [ha, e])
    refine ⟨fun huv => huB (huv.symm ▸ List.mem_of_mem_getLast? hvB),
      turn _ _ (List.reverse_perm _) (rev_chain hB) (by rw [List.head?_reverse, hvB]),
      b, A, B, hs, ha, fun hbu => huB (by simp [hbu]), ?_, turn _ _ (.refl _) hB rfl⟩
    intro ezb
    apply hz (A ++ z :: b :: B)
    · rw [hs]
      exact List.perm_middle
    · exact hA.append (.cons_cons ezb hB) (by simp [ha, e.symm])

private lemma prefix_at [DecidableEq V] {p A B : List V} {b : V}
    (hd : p.Nodup) (hs : p = A ++ b :: B) : p.take (p.idxOf b) = A := by
  subst p
  have h : b ∉ A := fun hb => hd.disjoint hb (by simp)
  rw [List.idxOf_append_of_notMem h, List.idxOf_cons_self, Nat.add_zero, List.take_left]

-- The common nonneighbors of u and z, except z itself, form an independent set W.
-- Distinct members miss distinct witnesses in N(z). Taking successors on p then
-- injects W into itself while omitting u.
private lemma spans [Finite V] (hf : ¬ Induces G coDiamond) (hc : Critical G n)
    {p : List V} {u v : V} (hp : p.IsChain G.Adj) (hd : p.Nodup)
    (hu : p.head? = some u) (hv : p.getLast? = some v)
    (hmax : ∀ z ∉ p, Blocked G p z) : ∀ x, x ∈ p := by
  classical
  by_contra! hm
  obtain ⟨y, hy⟩ := hm
  have hup : u ∈ p := List.mem_of_mem_head? hu
  have hvp : v ∈ p := List.mem_of_mem_getLast? hv
  obtain ⟨z, hz, t, ht, e⟩ := across hc (S := {w | w ∈ p}) ⟨u, hup⟩
    (fun he => hy (show y ∈ {w | w ∈ p} from he.symm ▸ Set.mem_univ y))
  have rot := fun {w} (hw : w ∈ p) (ew : G.Adj z w) =>
    rotate_at_neighbor hp hd hu hv (hmax z hz) hw ew
  obtain ⟨huv, nuv, _⟩ := rot ht e
  obtain ⟨nzu, nzv⟩ := endpoints hp hu hv (hmax z hz)
  have onPath : ∀ w, G.Adj z w → w ∈ p := by
    intro w ew
    by_contra hw
    obtain ⟨nwu, nwv⟩ := endpoints hp hu hv (hmax w hw)
    exact forbidden hf ew (fun he => hz (he.symm ▸ hup)) (fun he => hz (he.symm ▸ hvp))
      (fun he => hw (he.symm ▸ hup)) (fun he => hw (he.symm ▸ hvp)) huv nzu nzv nwu nwv nuv
  let W := {x : V // x ≠ z ∧ ¬ G.Adj z x ∧ ¬ G.Adj u x}
  have independent : ∀ x y : W, ¬ G.Adj x.val y.val := by
    intro x y exy
    have xu : x.val ≠ u := fun he =>
      y.property.2.2 (Eq.mp (congrArg (fun a => G.Adj a y.val) he) exy)
    have yu : y.val ≠ u := fun he =>
      x.property.2.2 (Eq.mp (congrArg (fun a => G.Adj a x.val) he) exy.symm)
    exact forbidden hf exy x.property.1 xu y.property.1 yu (fun he => hz (he.symm ▸ hup))
      (fun e => x.property.2.1 e.symm) (fun e => x.property.2.2 e.symm)
      (fun e => y.property.2.1 e.symm) (fun e => y.property.2.2 e.symm) nzu
  choose w hw hmiss using fun x : W => witness hc x.property.1
  have winj : Function.Injective w := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    have my : ¬ G.Adj (w x) y.val := he.symm ▸ hmiss y
    exact forbidden hf (hw x) x.property.1.symm y.property.1.symm
      (fun eq => x.property.2.1 (eq ▸ hw x))
      (fun eq => y.property.2.1 (eq ▸ hw x)) hxy x.property.2.1 y.property.2.1
      (hmiss x) my (independent x y)
  choose b A B hs ha hbu hzb hub using fun x : W => (rot (onPath _ (hw x)) (hw x)).2.2
  let f : W → W := fun x => ⟨b x, fun he => hz (by rw [hs x]; simp [he]), hzb x, hub x⟩
  have inj : Function.Injective f := by
    intro x y he
    have hb : b x = b y := congrArg Subtype.val he
    have hA : A x = A y := by
      rw [← prefix_at hd (hs x), ← prefix_at hd (hs y), hb]
    apply winj
    exact Option.some.inj ((ha x).symm.trans (by rw [hA, ha y]))
  let u' : W := ⟨u, fun he => hz (he ▸ hup), nzu, G.loopless.irrefl u⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj u'
  exact hbu x (congrArg Subtype.val hx)

private lemma spanning_walk [Finite V] (hf : ¬ Induces G coDiamond) (hc : Critical G n) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ x, x ∈ p.support := by
  classical
  have : Nonempty V := by
    by_contra! he
    exact hc.1 (Colorable.mono (Nat.zero_le n) (colorable_zero_iff.mpr he))
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, v, p, hp, spans hf hc p.isChain_adj_support hp.support_nodup
    (u := u) (v := v) (by rw [List.head?_eq_some_head p.support_ne_nil, p.head_support])
    (by rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]) ?_⟩
  intro z hz q hperm hchain
  have hlen := hperm.length_eq
  rw [List.length_cons, Walk.length_support] at hlen
  have hne : q ≠ [] := by intro hq; simp [hq] at hlen
  have hd : q.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz, hp.support_nodup⟩)
  have h := hmax _ _ (Walk.ofSupport q hne hchain) (.mk' (by simpa using hd))
  rw [Walk.length_ofSupport] at h
  omega

private lemma span_eq [Finite V] (hf : ¬ Induces G coDiamond) :
    pathSpan G = G.chromaticNumber := by
  classical
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨u, v, p, _, rfl⟩
    exact chromaticNumber_mono_of_hom (Embedding.induce _).toHom
  · by_cases ht : pathSpan G = ⊤
    · rw [ht]; exact le_top
    let n := (pathSpan G).toNat
    have hn : (n : ℕ∞) = pathSpan G := ENat.natCast_toNat ht
    rw [← hn, chromaticNumber_le_iff_colorable]
    by_contra hk
    obtain ⟨S, hc⟩ := critical_part hk
    obtain ⟨u, v, p, hp, hall⟩ := spanning_walk (free_induce hf S) hc
    let q := p.map (Embedding.induce S).toHom
    have hq : q.IsPath := by
      apply Walk.IsPath.mk'
      unfold q
      rw [Walk.support_map]
      exact hp.support_nodup.map Subtype.val_injective
    have he : (q.support.toFinset : Set V) = S := by
      ext x
      simp only [Finset.mem_coe, List.mem_toFinset, q, Walk.support_map, List.mem_map]
      exact ⟨fun ⟨y, _, h⟩ => h ▸ y.property, fun hx => ⟨⟨x, hx⟩, hall _, rfl⟩⟩
    apply hc.1
    rw [← chromaticNumber_le_iff_colorable, hn]
    apply le_sSup
    exact ⟨_, _, q, hq, by rw [he]⟩

end CoDiamondPath

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ¬ Induces G coDiamond) :
    ∀ S : Set V, pathSpan (G.induce S) = (G.induce S).chromaticNumber := by
  intro S
  exact CoDiamondPath.span_eq (CoDiamondPath.free_induce h S)
