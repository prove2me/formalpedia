-- Prove2me | solution 1 for FrictionAuction.proposition_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:08.49548+00:00
-- url     : https://prove2.me/submissions/84f6c22d-5772-4d8b-862f-70a1021165e9

import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2
import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Theorems.hex_d4.hex_07.Thm_FrictionAuction_rank_decomposition_after_perturbation
import Theorems.hex_b0.hex_6c.Thm_FrictionAuction_minimal_demand_base
import Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
import Theorems.hex_5e.hex_41.Thm_FrictionAuction_lemma_3_7
open FrictionAuction Finset Filter Topology
private lemma affineRight (q : ℝ → ℝ) (hp : IsPiecewiseLinear q) (p : ℝ) (hn : 0 ≤ p) :
    ∃ t > p, ∀ y ∈ Set.Ico p t, q y = q p + rderiv q p * (y-p) := by
  classical
  obtain ⟨K,b,a,c,b0,hm,H⟩ := hp
  let F := univ.filter (fun k => b k ≤ p)
  have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,b0 ▸ hn⟩⟩
  let k := F.max' hF
  have hk : b k ≤ p := (mem_filter.mp (F.max'_mem hF)).2
  obtain ⟨t,ht,Ht⟩ : ∃ t > p, ∀ y ∈ Set.Ico p t, q y = a k * y + c k := by
    by_cases hnext : k.val + 1 < K+1
    · let j : Fin (K+1) := ⟨k.val+1,hnext⟩
      have hlt : p < b j := by
        by_contra! hj
        have hle : j ≤ k := F.le_max' j (mem_filter.mpr ⟨mem_univ _,hj⟩)
        exact (show k < j by exact Nat.lt_succ_self _).not_ge hle
      exact ⟨b j,hlt,fun y hy => H k y (hk.trans hy.1) (fun _ => hy.2.le)⟩
    · exact ⟨p+1,by linarith,fun y hy => H k y (hk.trans hy.1) (fun h => (hnext h).elim)⟩
  have hder : HasDerivWithinAt q (a k) (Set.Ici p) p := by
    have h : HasDerivAt (fun y : ℝ => a k * y + c k) (a k) p := by
      simpa using ((hasDerivAt_id p).const_mul (a k)).add_const (c k)
    apply h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ Set.self_mem_Ici
    filter_upwards [Ico_mem_nhdsGE ht] with y hy using Ht y hy
  refine ⟨t,ht,fun y hy => ?_⟩
  rw [Ht y hy,Ht p ⟨le_rfl,ht⟩,rderiv,hder.derivWithin (uniqueDiffWithinAt_Ici p)]
  ring

private lemma localCosts {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 ≤ e → e < δ → ∀ (i : N) (j : M),
      mk.q i j ((p + e • d) j) = mk.q i j (p j) + e * (rderiv (mk.q i j) (p j) * d j) := by
  have each (i : N) (j : M) : ∀ᶠ e : ℝ in 𝓝[≥] 0,
      mk.q i j ((p + e • d) j) = mk.q i j (p j) + e * (rderiv (mk.q i j) (p j) * d j) := by
    obtain ⟨t,ht,H⟩ := affineRight _ (mk.q_pl i j) _ (hp j)
    have hcont : Continuous (fun e : ℝ => p j + e * d j) := by fun_prop
    have h : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), p j + e * d j < t :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using ht)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e hlt he
    change 0 ≤ e at he
    have eq := H _ ⟨le_add_of_nonneg_right (mul_nonneg he (hd j)),hlt⟩
    change mk.q i j (p j + e * d j) = _
    rw [eq]; ring
  have H := eventually_all.mpr (fun i => eventually_all.mpr (each i))
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp H
  exact ⟨δ,hδ,fun e he heδ => h ⟨he,heδ⟩⟩
open FrictionAuction Finset
private lemma restBase {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ) (x : M → ℤ)
    (S : Finset M) : restrictVec x S ∈ basePoly (restrictRank R S) ↔
      (∀ j ∈ S, 0 ≤ x j) ∧ (∀ A ⊆ S, setSum x A ≤ R A) ∧ setSum x S = R S := by
  classical
  have sumMap (A : Finset S) :
      setSum (restrictVec x S) A = setSum x (A.map (Function.Embedding.subtype _)) := by
    simp [setSum,restrictVec]
  have full : (univ : Finset S).map (Function.Embedding.subtype _) = S := by ext j; simp
  constructor
  · rintro ⟨⟨hn,hb⟩,ht⟩
    refine ⟨fun j hj => hn ⟨j,hj⟩,fun A hA => ?_,?_⟩
    · have h := hb (A.subtype (· ∈ S))
      simpa only [sumMap,restrictRank,subtype_map_of_mem hA] using h
    · simpa only [sumMap,restrictRank,full] using ht
  · rintro ⟨hn,hb,ht⟩
    refine ⟨⟨fun j => hn _ j.2,fun A => ?_⟩,?_⟩
    · rw [sumMap]
      exact hb _ (fun _ h => A.property_of_mem_map_subtype h)
    · simpa only [sumMap,restrictRank,full] using ht

private lemma contractBase {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ) (x : M → ℤ)
    (X : Finset M) : restrictVec x X ∈ basePoly (contractRank R X) ↔
      (∀ j ∈ X, 0 ≤ x j) ∧ (∀ A ⊆ X, setSum x A ≤ R (A ∪ (univ \ X)) - R (univ \ X)) ∧
      setSum x X = R univ - R (univ \ X) := by
  have eq : contractRank R X = restrictRank (fun A => R (A ∪ (univ \ X)) - R (univ \ X)) X := rfl
  rw [eq,restBase]
  have full : X ∪ (univ \ X) = univ := by ext j; by_cases h : j ∈ X <;> simp [h]
  simp only [full]

private lemma faceSplit {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ) (x : M → ℤ)
    (X : Finset M) (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B) :
    (x ∈ basePoly R ∧ setSum x (univ \ X) = R (univ \ X)) ↔
      restrictVec x (univ \ X) ∈ basePoly (restrictRank R (univ \ X)) ∧
      restrictVec x X ∈ basePoly (contractRank R X) := by
  rw [restBase,contractBase]
  let C := univ \ X
  have whole : setSum x C + setSum x X = setSum x univ := sum_sdiff (subset_univ _)
  have dis (A) (hA : A ⊆ X) : Disjoint A C :=
    disjoint_left.mpr (fun _ h hc => (mem_sdiff.mp hc).2 (hA h))
  constructor
  · rintro ⟨⟨⟨hn,hb⟩,ht⟩,hc⟩
    refine ⟨⟨fun j _ => hn j,fun A _ => hb A,hc⟩,⟨fun j _ => hn j,fun A hA => ?_,?_⟩⟩
    · have h := hb (A ∪ C)
      have eq : setSum x (A ∪ C) = setSum x A + setSum x C := sum_union (dis A hA)
      change setSum x C = R C at hc
      change setSum x A ≤ R (A ∪ C) - R C
      omega
    · change setSum x C = R C at hc
      change setSum x X = R univ - R C
      omega
  · rintro ⟨⟨hnC,hbC,htC⟩,⟨hnX,hbX,htX⟩⟩
    change setSum x C = R C at htC
    change setSum x X = R univ - R C at htX
    refine ⟨⟨⟨fun j => ?_,fun A => ?_⟩,by omega⟩,htC⟩
    · by_cases h : j ∈ X
      · exact hnX j h
      · exact hnC j (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    · let B := A ∩ X
      let D := A \ X
      have hB : B ⊆ X := inter_subset_right
      have hD : D ⊆ C := sdiff_subset_sdiff_left _ (subset_univ _)
      have eq : B ∪ D = A := by ext j; by_cases h : j ∈ X <;> simp [B,D,h]
      have hu : A ∪ C = B ∪ C := by ext j; by_cases h : j ∈ X <;> simp [B,C,h]
      have hi : A ∩ C = D := by ext; simp [D,C]
      have hs := subm A C
      rw [hu,hi] at hs
      have hxB := hbX B hB
      change setSum x B ≤ R (B ∪ C) - R C at hxB
      have hxD := hbC D hD
      have val : setSum x A = setSum x B + setSum x D :=
        eq ▸ sum_union ((dis B hB).mono_right hD)
      omega
open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩
private lemma minBelow {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (x) (hx : x ∈ demand mk i p) : ∃ y ∈ minDemand mk i p, y ≤ x := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hm z : z ∈ F ↔ z ∈ demand mk i p := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1
  obtain ⟨y,hyx,hy⟩ := F.finite_toSet.isPWO.exists_le_minimal ((hm _).2 hx)
  exact ⟨y,⟨(hm _).1 hy.1,fun z hz h => le_antisymm h (hy.2 ((hm _).2 hz) h)⟩,hyx⟩

private lemma minSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ minDemand mk i p, rankMin mk i S p = setSum x S) ∧
      ∀ x ∈ minDemand mk i p, setSum x S ≤ rankMin mk i S p := by
  classical
  let G := (boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)
  have hm z : z ∈ G ↔ z ∈ minDemand mk i p := by
    simp only [G,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := minBelow mk p i x hx
  have hn : G.Nonempty := ⟨y,(hm _).2 hy⟩
  have he : rankMin mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  exact ⟨⟨z,(hm _).1 hz,hit⟩,fun v hv => G.le_sup' _ ((hm _).2 hv)⟩

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hd : ∀ j, 0 ≤ d j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (∀ i : N, demand mk i (p + ε • d) ⊆
        {x | x ∈ demand mk i p ∧ setSum x (posSupp d) = req mk i (posSupp d) p}) ∧
      (∀ X₁ X₂ : Finset M, X₁ ⊆ posSupp d → X₂ ⊆ Finset.univ \ posSupp d →
        rankMinTot mk (X₁ ∪ X₂) (p + ε • d) =
            rankMinTot mk X₁ (p + ε • d) + rankMinTot mk X₂ p ∧
          rankMaxTot mk (X₁ ∪ X₂) (p + ε • d) =
            rankMinTot mk X₁ (p + ε • d) + rankMaxTot mk X₂ p) ∧
      (∀ i : N, minDemand mk i (p + ε • d) =
        {x | restrictVec x (Finset.univ \ posSupp d) ∈
              basePoly (restrictRank (fun Y => rankMin mk i Y p) (Finset.univ \ posSupp d)) ∧
            restrictVec x (posSupp d) ∈
              {y | y ∈ basePoly (contractedRank mk i p (posSupp d)) ∧
                ∀ y' ∈ basePoly (contractedRank mk i p (posSupp d)),
                  ∑ j : posSupp d, rderiv (mk.q i j) (p j) * d j * (y j : ℝ) ≤
                    ∑ j : posSupp d, rderiv (mk.q i j) (p j) * d j * (y' j : ℝ)}}) := by
  classical
  obtain ⟨a,ha,Ha⟩ := active_requirement_after_perturbation mk p d hp hd
  obtain ⟨b,hb,Hb⟩ := rank_decomposition_after_perturbation mk p d hp hd
  obtain ⟨c,hc,Hc⟩ := localCosts mk p d hp hd
  obtain ⟨l,hl,Hl⟩ := lemma_3_7 mk p d hp hd
  refine ⟨min (min a b) (min c l),lt_min (lt_min ha hb) (lt_min hc hl),fun e he heδ => ?_⟩
  obtain ⟨⟨hea,heb⟩,hec,hel⟩ := (by simpa only [lt_min_iff] using heδ :
    (e < a ∧ e < b) ∧ e < c ∧ e < l)
  refine ⟨Ha e he hea,Hb e he heb,fun i => ?_⟩
  let X := posSupp d
  let C := univ \ X
  let q := p + e • d
  let R := fun S => rankMin mk i S p
  let w := fun j => rderiv (mk.q i j) (p j) * d j
  let cost := fun (y : X → ℤ) => ∑ j : X, w j * (y j : ℝ)
  have changeU (x : M → ℤ) : utility mk i x q = utility mk i x p - e * cost (restrictVec x X) := by
    have off j (hj : j ∉ X) : d j = 0 :=
      le_antisymm (not_lt.mp (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))) (hd j)
    have hs : (∑ j, w j * (x j : ℝ)) = cost (restrictVec x X) := by
      change _ = ∑ j : X, w j * (x j : ℝ)
      rw [Finset.sum_coe_sort X (fun j => w j * (x j : ℝ))]
      exact (sum_subset (subset_univ X) (fun j _ hj => by simp [w,off j hj])).symm
    unfold utility
    change mk.v i x - (∑ j, mk.q i j ((p + e • d) j) * (x j : ℝ)) = _
    simp_rw [Hc e he.le hec i,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [← hs]
    dsimp only [w]; ring
  obtain ⟨base,subm⟩ := minimal_demand_base mk p hp i
  have split x : (x ∈ minDemand mk i p ∧ setSum x C = R C) ↔
      restrictVec x C ∈ basePoly (restrictRank R C) ∧ restrictVec x X ∈ basePoly (contractRank R X) := by
    rw [base]
    exact faceSplit R x X subm
  have newFace (x) (hx : x ∈ minDemand mk i q) :
      restrictVec x C ∈ basePoly (restrictRank R C) ∧ restrictVec x X ∈ basePoly (contractRank R X) := by
    have hx0 := (Hl e he hel i).2 hx
    have hxB := base ▸ hx0
    have H := (Ha e he hea i x hx.1).2
    rw [requirement_rank_complement mk p hp] at H
    have htotal : setSum x univ = R univ := hxB.2
    have hsum : setSum x C + setSum x X = setSum x univ := sum_sdiff (subset_univ _)
    change setSum x X = R univ - R C at H
    exact (split x).1 ⟨hx0,by omega⟩
  ext x
  constructor
  · intro hx
    obtain ⟨h1,h2⟩ := newFace x hx
    refine ⟨h1,h2,fun y hy => ?_⟩
    let z := fun j => if h : j ∈ X then y ⟨j,h⟩ else x j
    have hC : restrictVec z C = restrictVec x C := by
      ext j
      simp [restrictVec,z,(mem_sdiff.mp j.2).2]
    have hX : restrictVec z X = y := by ext j; simp [restrictVec,z,j.2]
    have hz0 := ((split z).2 ⟨hC ▸ h1,hX ▸ hy⟩).1
    have hx0 := (Hl e he hel i).2 hx
    have eq := le_antisymm (hz0.1.2 x hx0.1.1) (hx0.1.2 z hz0.1.1)
    have hle := hx.1.2 z hz0.1.1
    change utility mk i z q ≤ utility mk i x q at hle
    rw [changeU,changeU,hX,eq] at hle
    change cost (restrictVec x X) ≤ cost y
    exact le_of_mul_le_mul_left (by linarith only [hle] : e * cost (restrictVec x X) ≤ e * cost y) he
  · rintro ⟨h1,h2,hm⟩
    have hx := ((split x).2 ⟨h1,h2⟩).1
    obtain ⟨z,hz,_⟩ := (minSpec mk q i X).1
    have hz0 := (Hl e he hel i).2 hz
    have eq := le_antisymm (hz0.1.2 x hx.1.1) (hx.1.2 z hz0.1.1)
    have hz2 := (newFace z hz).2
    have low : cost (restrictVec x X) ≤ cost (restrictVec z X) := hm _ hz2
    have hu : utility mk i z q ≤ utility mk i x q := by
      rw [changeU,changeU,eq]
      linarith only [mul_le_mul_of_nonneg_left low he.le]
    exact ⟨⟨hx.1.1,fun y hy => (hz.1.2 y hy).trans hu⟩,
      fun y hy h => hx.2 y ((Hl e he hel i).1 hy) h⟩
