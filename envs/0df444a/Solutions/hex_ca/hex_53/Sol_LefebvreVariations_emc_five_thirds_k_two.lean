-- Prove2me | solution 1 for LefebvreVariations.emc_five_thirds_k_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:42:14.326891+00:00
-- url     : https://prove2.me/submissions/5fdbf174-6c47-4fa3-a60f-b627000c59ac

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax


open FranklKupavskii2022.EMC

namespace EMCK2Aux

open Finset SimpleGraph

/-- Pairs of `T` meeting `S`: `C(|T|,2) - C(|T|-|S|,2)` of them. -/
lemma card_meet (T S : Finset ℕ) (hST : S ⊆ T) :
    ((T.powersetCard 2).filter (fun e => ¬ Disjoint e S)).card + (T.card - S.card).choose 2
      = T.card.choose 2 := by
  have h1 : (T.powersetCard 2).filter (fun e => Disjoint e S) = (T \ S).powersetCard 2 := by
    ext e; simp only [mem_filter, mem_powersetCard, subset_sdiff]; tauto
  have h2 := card_filter_add_card_filter_not (s := T.powersetCard 2)
    (fun e => Disjoint e S)
  rw [h1, card_powersetCard, card_powersetCard, card_sdiff_of_subset hST] at h2
  omega

lemma choose_super (x y : ℕ) : (x+1).choose 2 + (y+1).choose 2 ≤ (x+y+1).choose 2 := by
  rw [← Nat.cast_le (α := ℚ)]
  push_cast [Nat.cast_choose_two]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) x) (Nat.cast_nonneg (α := ℚ) y)]

lemma sum_choose_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ S, 1 ≤ a i) :
    ∑ i ∈ S, (a i).choose 2 ≤ (∑ i ∈ S, a i - S.card + 1).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj, card_insert_of_notMem hj]
    have h1 := ha j (mem_insert_self _ _)
    have hS : S.card ≤ ∑ i ∈ S, a i := by
      calc S.card = ∑ i ∈ S, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i hi => ha i (mem_insert_of_mem hi))
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi))
    obtain ⟨x, hx⟩ : ∃ x, a j = x + 1 := ⟨a j - 1, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, ∑ i ∈ S, a i = S.card + y := ⟨_, (Nat.add_sub_of_le hS).symm⟩
    have e1 : a j + ∑ i ∈ S, a i - (S.card + 1) + 1 = x + y + 1 := by omega
    have e2 : ∑ i ∈ S, a i - S.card + 1 = y + 1 := by omega
    rw [e1, hx]; rw [e2] at ih'
    have := choose_super x y
    omega

/-- Pairs of `R` on which `f` is constant. -/
lemma card_same_le {β : Type*} [DecidableEq β] (R : Finset ℕ) (f : ℕ → β) :
    ((R.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, f a = f b)).card ≤
      (R.card - (R.image f).card + 1).choose 2 := by
  calc _ ≤ ((R.image f).biUnion (fun c => (R.filter (fun x => f x = c)).powersetCard 2)).card := by
        apply card_le_card
        intro e he
        simp only [mem_filter, mem_powersetCard] at he
        obtain ⟨⟨hsub, hcard⟩, hsame⟩ := he
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
        simp only [mem_biUnion, mem_image, mem_powersetCard]
        refine ⟨f a, ⟨a, hsub (by simp), rfl⟩, ?_, hcard⟩
        intro x hx
        simp only [mem_filter]
        exact ⟨hsub hx, hsame x hx a (by simp)⟩
    _ ≤ ∑ c ∈ R.image f, ((R.filter (fun x => f x = c)).powersetCard 2).card := card_biUnion_le
    _ = ∑ c ∈ R.image f, (R.filter (fun x => f x = c)).card.choose 2 := by
        simp only [card_powersetCard]
    _ ≤ (∑ c ∈ R.image f, (R.filter (fun x => f x = c)).card - (R.image f).card + 1).choose 2 :=
        sum_choose_le _ _ (fun c hc => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
          exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)
    _ = _ := by rw [← card_eq_sum_card_image]

lemma arith (n s w : ℕ) (hw : w ≤ s) (hs : 9 ≤ s) (hn : 8 * s ≤ 3 * n) :
    n.choose 2 - (n - w).choose 2 + (2 * s - 2 * w + 1).choose 2 ≤
      n.choose 2 - (n - s).choose 2 := by
  have h1 : (n - w).choose 2 ≤ n.choose 2 := Nat.choose_le_choose _ (by omega)
  have h2 : (n - s).choose 2 + (2 * s - 2 * w + 1).choose 2 ≤ (n - w).choose 2 := by
    obtain ⟨a, rfl⟩ : ∃ a, n = s + a := ⟨n - s, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = w + t := ⟨s - w, by omega⟩
    have e1 : w + t + a - (w + t) = a := by omega
    have e2 : 2 * (w + t) - 2 * w + 1 = 2 * t + 1 := by omega
    have e3 : w + t + a - w = a + t := by omega
    rw [e1, e2, e3, ← Nat.cast_le (α := ℚ)]
    push_cast [Nat.cast_choose_two]
    have ha : (3 : ℚ) * (t + 1) ≤ 2 * a := by
      have : (3 : ℚ) * (w + t + 1) ≤ 2 * a := by
        have h3 : (8 : ℚ) * (w + t) ≤ 3 * (w + t + a) := by exact_mod_cast hn
        have h4 : (9 : ℚ) ≤ w + t := by exact_mod_cast hs
        linarith
      have : (0 : ℚ) ≤ w := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℚ) t)]
  omega

abbrev V (N : ℕ) := {x : ℕ // x ∈ Finset.Icc 1 N}

/-- `F` on `[1,n]`, plus the vertices `n+1..N` joined to everything. -/
def G (n N : ℕ) (F : Finset (Finset ℕ)) : SimpleGraph (V N) :=
  SimpleGraph.fromRel (fun x y => ({x.1, y.1} : Finset ℕ) ∈ F ∨ n < x.1)

lemma G_adj (n N : ℕ) (F : Finset (Finset ℕ)) (x y : V N) :
    (G n N F).Adj x y ↔ x ≠ y ∧ (({x.1, y.1} : Finset ℕ) ∈ F ∨ n < x.1 ∨ n < y.1) := by
  simp only [G, fromRel_adj, pair_comm y.1 x.1]
  tauto

lemma card_old (n N : ℕ) (hnN : n ≤ N) :
    ((Finset.univ : Finset (V N)).filter (fun v => v.1 ≤ n)).card = n := by
  rw [← card_map (Function.Embedding.subtype _)]
  have : ((Finset.univ : Finset (V N)).filter (fun v => v.1 ≤ n)).map
      (Function.Embedding.subtype _) = Finset.Icc 1 n := by
    ext x; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      Subtype.exists, exists_and_right, exists_eq_right, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  rw [this, Nat.card_Icc]; omega

lemma card_univ_V (N : ℕ) : (Finset.univ : Finset (V N)).card = N := by
  rw [card_univ, Fintype.card_coe, Nat.card_Icc]; omega

lemma pm_bound (n N : ℕ) (hnN : n ≤ N) (F : Finset (Finset ℕ)) (M : (G n N F).Subgraph)
    (hM : M.IsPerfectMatching) : n - (N - n) ≤ 2 * matchingNumber F := by
  classical
  have hex : ∀ v, ∃ w, M.Adj v w := fun v => (Subgraph.isPerfectMatching_iff.mp hM v).exists
  choose p hp using hex
  have huniq : ∀ v w, M.Adj v w → w = p v := fun v w h => hM.1.eq_of_adj_left h (hp v)
  have pinj : Function.Injective p := fun a b h => hM.1.eq_of_adj_right (hp a) (h ▸ hp b)
  set B0 := (Finset.univ : Finset (V N)).filter (fun v => v.1 ≤ n) with hB0def
  set A := B0.filter (fun v => (p v).1 ≤ n) with hAdef
  set Fam := A.image (fun v => ({v.1, (p v).1} : Finset ℕ)) with hFamdef
  have hB0 : B0.card = n := card_old n N hnN
  have hnew : ((Finset.univ : Finset (V N)).filter (fun v => ¬ v.1 ≤ n)).card = N - n := by
    have := card_filter_add_card_filter_not (s := (Finset.univ : Finset (V N))) (fun v => v.1 ≤ n)
    rw [card_univ_V] at this; have := card_old n N hnN; omega
  have hA : n - (N - n) ≤ A.card := by
    rw [hAdef]
    have h1 : (B0.filter (fun v => ¬ (p v).1 ≤ n)).card ≤ N - n := by
      rw [← hnew]
      apply card_le_card_of_injOn p (fun v hv => by simp at hv ⊢; omega) pinj.injOn
    have := card_filter_add_card_filter_not (s := B0) (fun v => (p v).1 ≤ n)
    omega
  have hAF : A.card ≤ 2 * Fam.card := by
    apply card_le_mul_card_image
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    calc _ ≤ ({v.1, (p v).1} : Finset ℕ).card := by
          apply card_le_card_of_injOn Subtype.val
          · intro x hx
            rw [coe_filter] at hx
            rw [mem_coe, ← hx.2]; simp
          · intro a _ b _ h; exact Subtype.ext h
      _ ≤ 2 := card_le_two
  have hFamF : Fam ⊆ F := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    have hv' : v.1 ≤ n ∧ (p v).1 ≤ n := by simpa [hAdef, hB0def] using hv
    have := (G_adj n N F v (p v)).mp (M.adj_sub (hp v))
    rcases this.2 with h | h | h
    · exact h
    · omega
    · omega
  have hFamM : ∀ X ∈ Fam, ∀ Y ∈ Fam, X ≠ Y → Disjoint X Y := by
    intro X hX Y hY hXY
    obtain ⟨v, -, rfl⟩ := mem_image.mp hX
    obtain ⟨w, -, rfl⟩ := mem_image.mp hY
    rw [Finset.disjoint_left]
    intro x hx hx'
    apply hXY
    simp only [mem_insert, mem_singleton] at hx hx'
    have hpv := hp v
    have hpw := hp w
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · have := Subtype.ext h; subst this; rfl
    · have h' : v = p w := Subtype.ext h
      have : w = p v := huniq v w (h' ▸ hpw.symm)
      rw [← this, h']; exact pair_comm _ _
    · have h' : p v = w := Subtype.ext h
      have : v = p w := huniq w v (h' ▸ hpv.symm)
      rw [h', ← this]; exact pair_comm _ _
    · have h' : p v = p w := Subtype.ext h
      have := pinj h'; subst this; rfl
  have : Fam.card ≤ matchingNumber F := by
    unfold matchingNumber
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hFamF, hFamM⟩)
  omega

lemma violator_props (n N : ℕ) (hEven : Even N) (F : Finset (Finset ℕ))
    (u : Set (V N)) (hu : (G n N F).IsTutteViolator u) :
    u.ncard + 2 ≤ ((⊤ : (G n N F).Subgraph).deleteVerts u).coe.oddComponents.ncard ∧
    (∀ v : V N, n < v.1 → v ∈ u) := by
  classical
  set H := ((⊤ : (G n N F).Subgraph).deleteVerts u).coe with hH
  have hlt : u.ncard < H.oddComponents.ncard := hu
  have hcardV : Nat.card (V N) = N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]; omega
  have hcard : Nat.card ↥((⊤ : (G n N F).Subgraph).deleteVerts u).verts = N - u.ncard := by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Nat.card_coe_set_eq,
      Set.ncard_sdiff (Set.subset_univ u), Set.ncard_univ, hcardV]
  have hpar : Odd H.oddComponents.ncard ↔ Odd (N - u.ncard) := by
    rw [odd_ncard_oddComponents, hcard]
  have hule : u.ncard ≤ N := by have := Set.ncard_le_card u; rw [hcardV] at this; exact this
  have hq : u.ncard + 2 ≤ H.oddComponents.ncard := by
    rw [Nat.odd_iff, Nat.odd_iff] at hpar
    obtain ⟨r, hr⟩ := hEven
    omega
  refine ⟨hq, ?_⟩
  intro v hv
  by_contra hvu
  have hvH : v ∈ ((⊤ : (G n N F).Subgraph).deleteVerts u).verts := by simp [hvu]
  set v' : ↥((⊤ : (G n N F).Subgraph).deleteVerts u).verts := ⟨v, hvH⟩
  have hsub : H.oddComponents ⊆ {H.connectedComponentMk v'} := by
    intro c _
    induction c using ConnectedComponent.ind with
    | h x =>
      rw [Set.mem_singleton_iff]
      by_cases hx : x = v'
      · rw [hx]
      · apply ConnectedComponent.connectedComponentMk_eq_of_adj
        rw [hH, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, G_adj]
        refine ⟨by simp, ?_, by simp, hvu, ?_, Or.inr (Or.inr hv)⟩
        · have := x.2; simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff] at this; exact this.2
        · intro h; exact hx (Subtype.ext h)
  have := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at this
  omega

theorem upper (n s : ℕ) (hs : 9 ≤ s) (hn : 8 * s ≤ 3 * n) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Icc 1 n).powersetCard 2) (hν : matchingNumber F ≤ s) :
    F.card ≤ n.choose 2 - (n - s).choose 2 := by
  classical
  set N := n + (n - 2 * s - 2) with hN
  have hnN : n ≤ N := by omega
  have hEven : Even N := ⟨n - s - 1, by omega⟩
  have hnoPM : ¬ ∃ M : (G n N F).Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    have := pm_bound n N hnN F M hM
    omega
  rw [tutte] at hnoPM
  push Not at hnoPM
  obtain ⟨u, hu⟩ := hnoPM
  obtain ⟨hq, hnew⟩ := violator_props n N hEven F u hu
  set H := ((⊤ : (G n N F).Subgraph).deleteVerts u).coe with hH
  set W : Finset ℕ := ((Finset.univ : Finset (V N)).filter (fun v => v ∈ u ∧ v.1 ≤ n)).map
    (Function.Embedding.subtype _) with hW
  have hmemW : ∀ x, x ∈ W ↔ ∃ h : x ∈ Icc 1 N, (⟨x, h⟩ : V N) ∈ u ∧ x ≤ n := by
    intro x; simp [hW]
  have hWsub : W ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨h, -, hxn⟩ := (hmemW x).mp hx
    rw [mem_Icc] at h ⊢; omega
  have hu_card : u.ncard = W.card + (N - n) := by
    rw [Set.ncard_eq_toFinset_card']
    have e1 : u.toFinset = (Finset.univ : Finset (V N)).filter (· ∈ u) := by ext; simp
    have e2 : (u.toFinset.filter (fun v => v.1 ≤ n)).card = W.card := by
      rw [hW, card_map, e1, filter_filter]
    have e3 : u.toFinset.filter (fun v => ¬ v.1 ≤ n) =
        (Finset.univ : Finset (V N)).filter (fun v => ¬ v.1 ≤ n) := by
      ext v; simp only [Set.mem_toFinset, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨hnew v (by omega), h⟩
    have e4 := card_filter_add_card_filter_not (s := (Finset.univ : Finset (V N)))
      (fun v => v.1 ≤ n)
    rw [card_univ_V, card_old n N hnN] at e4
    have e5 := card_filter_add_card_filter_not (s := u.toFinset) (fun v => v.1 ≤ n)
    rw [e3, e2] at e5
    omega
  set R := Icc 1 n \ W with hR
  have hRcard : R.card = n - W.card := by
    rw [hR, card_sdiff_of_subset hWsub, Nat.card_Icc]; omega
  have memN : ∀ x ∈ R, x ∈ Icc 1 N := by
    intro x hx; rw [hR, mem_sdiff, mem_Icc] at hx; rw [mem_Icc]; omega
  have memU : ∀ (x : ℕ) (h : x ∈ R), (⟨x, memN x h⟩ : V N) ∉ u := by
    intro x h hu'
    rw [hR, mem_sdiff] at h
    exact h.2 ((hmemW x).mpr ⟨memN x (by rw [hR, mem_sdiff]; exact h), hu', (mem_Icc.mp h.1).2⟩)
  have memH : ∀ (x : ℕ) (h : x ∈ R),
      (⟨x, memN x h⟩ : V N) ∈ ((⊤ : (G n N F).Subgraph).deleteVerts u).verts := by
    intro x h; simp [memU x h]
  let f : ℕ → Option H.ConnectedComponent := fun x =>
    if h : x ∈ R then some (H.connectedComponentMk ⟨⟨x, memN x h⟩, memH x h⟩) else none
  have hk1 : H.oddComponents.ncard ≤ (R.image f).card := by
    rw [← Set.ncard_coe_finset (R.image f)]
    apply Set.ncard_le_ncard_of_injOn some
    · intro c _
      induction c using ConnectedComponent.ind with
      | h y =>
        obtain ⟨⟨x, hxN⟩, hxH⟩ := y
        have hxu : (⟨x, hxN⟩ : V N) ∉ u := by
          simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff] at hxH; exact hxH.2
        have hxn : x ≤ n := by
          by_contra h; exact hxu (hnew _ (by simp only; omega))
        have hxR : x ∈ R := by
          rw [hR, mem_sdiff, mem_Icc]
          refine ⟨⟨(mem_Icc.mp hxN).1, hxn⟩, fun hw => ?_⟩
          obtain ⟨h', hu', -⟩ := (hmemW x).mp hw
          exact hxu hu'
        simp only [coe_image, Set.mem_image, mem_coe]
        exact ⟨x, hxR, by simp only [f, dif_pos hxR]⟩
    · intro a _ b _ h; exact Option.some_injective _ h
  have hk2 : (R.image f).card ≤ R.card := card_image_le
  have hcover : F ⊆ ((Icc 1 n).powersetCard 2).filter (fun e => ¬ Disjoint e W) ∪
      (R.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, f a = f b) := by
    intro e he
    have he' := hF he
    rw [mem_union]
    by_cases hd : Disjoint e W
    · right
      rw [mem_powersetCard] at he'
      have hsub : e ⊆ R := subset_sdiff.mpr ⟨he'.1, hd⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, he'.2⟩, ?_⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he'.2
      have ha : a ∈ R := hsub (by simp)
      have hb : b ∈ R := hsub (by simp)
      have hadj : H.Adj ⟨⟨a, memN a ha⟩, memH a ha⟩ ⟨⟨b, memN b hb⟩, memH b hb⟩ := by
        rw [hH, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, G_adj]
        refine ⟨by simp, memU a ha, by simp, memU b hb, ?_, Or.inl he⟩
        intro h; exact hab (congrArg Subtype.val h)
      have hfab : f a = f b := by
        simp only [f, dif_pos ha, dif_pos hb]
        exact congrArg some (ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
      intro x hx y hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact hfab
      · exact hfab.symm
      · rfl
    · left; exact mem_filter.mpr ⟨he', hd⟩
  have hA := card_meet (Icc 1 n) W hWsub
  have hB := card_same_le R f
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hA
  have hw : W.card ≤ s := by omega
  have hc : R.card - (R.image f).card + 1 ≤ 2 * s - 2 * W.card + 1 := by omega
  have hch := Nat.choose_le_choose 2 hc
  have h1 := card_le_card hcover
  have h2 := card_union_le (((Icc 1 n).powersetCard 2).filter (fun e => ¬ Disjoint e W))
    ((R.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, f a = f b))
  have := arith n s W.card hw hs hn
  omega

end EMCK2Aux

open Finset in
theorem solution :
    ∃ s₀ : ℕ, ∀ n s : ℕ, s₀ ≤ s →
      (5 / 3 : ℝ) * s * 2 - (2 / 3) * s ≤ n →
      emcMax n 2 s = n.choose 2 - (n - s).choose 2 := by
  classical
  refine ⟨9, fun n s hs hn => ?_⟩
  have hn' : 8 * s ≤ 3 * n := by
    have : (8 * s : ℝ) ≤ 3 * n := by linarith
    exact_mod_cast this
  apply le_antisymm
  · unfold emcMax
    apply Finset.sup_le
    intro F hF
    rw [mem_filter, mem_powerset] at hF
    exact EMCK2Aux.upper n s hs hn' F hF.1 hF.2
  · set Fs := ((Icc 1 n).powersetCard 2).filter (fun e => ¬ Disjoint e (Icc 1 s)) with hFs
    have hsub : Icc 1 s ⊆ Icc 1 n := Icc_subset_Icc le_rfl (by omega)
    have hcard := EMCK2Aux.card_meet (Icc 1 n) (Icc 1 s) hsub
    rw [Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at hcard
    rw [← hFs] at hcard
    have hmatch : matchingNumber Fs ≤ s := by
      unfold matchingNumber
      apply Finset.sup_le
      intro M hM
      rw [mem_filter, mem_powerset] at hM
      have hne : ∀ e ∈ M, (e ∩ Icc 1 s).Nonempty := by
        intro e he
        have := (mem_filter.mp (hM.1 he)).2
        exact Finset.not_disjoint_iff_nonempty_inter.mp this
      calc M.card ≤ (Icc 1 s).card := by
            apply card_le_card_of_injOn
              (fun e => if h : (e ∩ Icc 1 s).Nonempty then h.choose else 0)
            · intro e he
              simp only [dif_pos (hne e he)]
              exact (mem_inter.mp (hne e he).choose_spec).2
            · intro e he e' he' h
              simp only [dif_pos (hne e he), dif_pos (hne e' he')] at h
              by_contra hee
              have hd := hM.2 e he e' he' hee
              have h1 := (mem_inter.mp (hne e he).choose_spec).1
              have h2 := (mem_inter.mp (hne e' he').choose_spec).1
              rw [h] at h1
              exact Finset.disjoint_left.mp hd h1 h2
        _ = s := by simp
    have : Fs.card ≤ emcMax n 2 s := by
      unfold emcMax
      exact Finset.le_sup (f := Finset.card)
        (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), hmatch⟩)
    omega
