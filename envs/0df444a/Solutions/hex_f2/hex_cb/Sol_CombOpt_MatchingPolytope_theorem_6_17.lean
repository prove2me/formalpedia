-- Prove2me | solution 1 for CombOpt.MatchingPolytope.theorem_6_17
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:38.390496+00:00
-- url     : https://prove2.me/submissions/9ddad272-5a84-430b-b6bc-c22bcca4b6c2

import Mathlib
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_d5.hex_2e.Def_CombOpt_MatchingPolytope_IsProperFace
import Definitions.hex_9a.hex_6f.Def_CombOpt_MatchingPolytope_IsFacet
import Definitions.hex_4a.hex_a7.Def_CombOpt_MatchingPolytope_inducedFace
import Definitions.hex_98.hex_72.Def_CombOpt_MatchingPolytope_systemSol
import Definitions.hex_2a.hex_22.Def_CombOpt_MatchingPolytope_IsMinimalSystem
open Set Filter Topology Matrix CombOpt.MatchingPolytope
open scoped Matrix

private lemma midpoint_dot {ι : Type*} [Fintype ι] (c x y : ι → ℝ) :
    c ⬝ᵥ ((1/2 : ℝ) • (x+y)) = (c ⬝ᵥ x + c ⬝ᵥ y)/2 := by
  rw [dotProduct_smul,dotProduct_add,smul_eq_mul]; ring

private lemma slack_point {ι I : Type*} [Fintype ι] [Fintype I] (A : I → ι → ℝ) (b : I → ℝ)
    (F : Set (ι → ℝ)) (hn : F.Nonempty) (valid : ∀ x ∈ F, ∀ j, A j ⬝ᵥ x ≤ b j)
    (mid : ∀ x ∈ F, ∀ y ∈ F, (1/2 : ℝ) • (x+y) ∈ F) :
    ∃ x ∈ F, ∀ j, (∃ y ∈ F, A j ⬝ᵥ y < b j) → A j ⬝ᵥ x < b j := by
  classical
  suffices ∀ s : Finset I, ∃ x ∈ F, ∀ j ∈ s, (∃ y ∈ F, A j ⬝ᵥ y < b j) → A j ⬝ᵥ x < b j by
    simpa using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨hn.choose,hn.choose_spec,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,sl⟩ := ih
    by_cases e : ∃ y ∈ F, A i ⬝ᵥ y < b i
    · obtain ⟨y,hy,hy'⟩ := e; refine ⟨_,mid x hx y hy,?_⟩; intro j hj he; rw [midpoint_dot]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith [valid x hx j]
      · linarith [sl j hj he, valid y hy j]
    · refine ⟨x,hx,?_⟩; intro j hj he; rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (e he).elim
      · exact sl j hj he

private lemma step_slack {ι I : Type*} [Fintype ι] [Finite I] (A : I → ι → ℝ) (b : I → ℝ) (x v : ι → ℝ)
    (h : ∀ i, A i ⬝ᵥ x < b i) : ∃ s : ℝ, 0 < s ∧ ∀ i, A i ⬝ᵥ (x+s • v) < b i := by
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, A i ⬝ᵥ (x+s • v) < b i := by
    apply eventually_all.mpr; intro i
    have hc : Continuous (fun s : ℝ => A i ⬝ᵥ x + s * (A i ⬝ᵥ v)) := continuous_const.add (continuous_id.mul continuous_const)
    have t := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [zero_mul,add_zero] at t
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using t.eventually_lt_const (h i)
  obtain ⟨s,hs,hspos⟩ := (near.and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s)).exists
  exact ⟨s,hspos,hs⟩

private lemma proper_row {ι : Type*} [Fintype ι] {p q : ℕ} (E : Fin p → ι → ℝ) (d : Fin p → ℝ)
    (A : Fin q → ι → ℝ) (b : Fin q → ℝ) (F : Set (ι → ℝ)) (hf : IsProperFace (systemSol E d A b) F) :
    ∃ i, F ⊆ inducedFace (systemSol E d A b) (A i) (b i) := by
  classical
  let P := systemSol E d A b
  obtain ⟨hface,hn,hne⟩ := hf
  rcases hface with e | e | ⟨w,t,⟨_,valid,_⟩,eq⟩
  · exact (hn.ne_empty e).elim
  · exact (hne e).elim
  have sub : F ⊆ P := eq ▸ inter_subset_left
  have hw (x) (hx : x ∈ F) : w ⬝ᵥ x = t := (eq ▸ hx : x ∈ P ∩ {x | w ⬝ᵥ x = t}).2
  obtain ⟨x,hx,sl⟩ := slack_point A b F hn (fun y hy => (sub hy).2) (by
    intro u hu v hv; rw [eq]; refine ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
    · rw [midpoint_dot,(sub hu).1 j,(sub hv).1 j]; ring
    · rw [midpoint_dot]; linarith [(sub hu).2 j,(sub hv).2 j]
    · change w ⬝ᵥ _ = t; rw [midpoint_dot,hw u hu,hw v hv]; ring)
  obtain ⟨y,hy,hyF⟩ := Set.not_subset.mp fun h : P ⊆ F => hne (sub.antisymm h)
  have hyw := lt_of_le_of_ne (valid hy) fun e => hyF (eq.symm ▸ ⟨hy,e⟩)
  by_contra! no
  have strict (j) : A j ⬝ᵥ x < b j := by
    obtain ⟨z,hz,hnz⟩ := Set.not_subset.mp (no j)
    exact sl j ⟨z,hz,lt_of_le_of_ne ((sub hz).2 j) fun e => hnz ⟨sub hz,e⟩⟩
  obtain ⟨s,hs,hsA⟩ := step_slack A b x (x-y) strict
  have mem : x+s • (x-y) ∈ P := ⟨fun j => by simp [dotProduct_add,dotProduct_smul,dotProduct_sub,(sub hx).1 j,hy.1 j],fun j => (hsA j).le⟩
  have bad : w ⬝ᵥ (x+s • (x-y)) ≤ t := valid mem; rw [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul,hw x hx] at bad
  nlinarith [mul_pos hs (sub_pos.mpr hyw)]

theorem solution {ι : Type*} [Fintype ι] {p q : ℕ} (E : Fin p → ι → ℝ) (d : Fin p → ℝ)
    (A : Fin q → ι → ℝ) (b : Fin q → ℝ) (hn : (systemSol E d A b).Nonempty) :
    IsMinimalSystem E d A b ↔ LinearIndependent ℝ E ∧
      (∀ i, IsFacet (systemSol E d A b) (inducedFace (systemSol E d A b) (A i) (b i))) ∧
      Function.Injective (fun i => inducedFace (systemSol E d A b) (A i) (b i)) := by
  classical
  let P := systemSol E d A b
  let F (i : Fin q) := inducedFace P (A i) (b i)
  let Q (i : Fin q) := systemSol E d (fun k : {j // j ≠ i} => A k) (fun k => b k)
  let U (i : Fin p) := systemSol (fun k : {j // j ≠ i} => E k) (fun k => d k) A b
  have subQ (i) : P ⊆ Q i := fun _ hx => ⟨hx.1,fun k => hx.2 k⟩
  have subU (i) : P ⊆ U i := fun _ hx => ⟨fun k => hx.1 k,hx.2⟩
  have nonstrict (non : ∀ i, F i ≠ P) : ∃ x ∈ P, ∀ i, A i ⬝ᵥ x < b i := by
    obtain ⟨x,hx,all⟩ := slack_point A b P hn (fun _ hx => hx.2) (by
      intro x hx y hy; refine ⟨fun j => ?_,fun j => ?_⟩
      · rw [midpoint_dot,hx.1 j,hy.1 j]; ring
      · rw [midpoint_dot]; linarith [hx.2 j,hy.2 j])
    refine ⟨x,hx,fun j => all j ?_⟩
    obtain ⟨y,hy,hny⟩ := Set.not_subset.mp fun h : P ⊆ F j => non j (Set.Subset.antisymm (fun _ hz => hz.1) h)
    exact ⟨y,hy,lt_of_le_of_ne (hy.2 j) fun e => hny ⟨hy,e⟩⟩
  change ((∀ i, F i ≠ P) ∧ (∀ i, Q i ≠ P) ∧ ∀ i, U i ≠ P) ↔ LinearIndependent ℝ E ∧ (∀ i, IsFacet P (F i)) ∧ Function.Injective F
  constructor
  · rintro ⟨non,omitA,omitE⟩; obtain ⟨x,hx,sl⟩ := nonstrict non
    have li : LinearIndependent ℝ E := by
      apply linearIndependent_iff'.mpr; intro s g hg i hi
      obtain ⟨z,hz,hnz⟩ := Set.not_subset.mp fun h : U i ⊆ P => omitE i (h.antisymm (subU i))
      have dz (j) (hj : j ≠ i) : E j ⬝ᵥ (z-x) = 0 := by rw [dotProduct_sub,hz.1 ⟨j,hj⟩,hx.1 j,sub_self]
      have dne : E i ⬝ᵥ (z-x) ≠ 0 := by
        rw [dotProduct_sub,sub_ne_zero]; intro e; apply hnz; refine ⟨fun j => ?_,hz.2⟩
        by_cases hji : j = i
        · subst j; exact e.trans (hx.1 i)
        · exact hz.1 ⟨j,hji⟩
      have h := congrArg (fun c => c ⬝ᵥ (z-x)) hg
      simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at h
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [dz j hj,mul_zero])] at h
      exact (mul_eq_zero.mp h).resolve_right dne
    have pt (i) : ∃ y ∈ F i, ∀ j, j ≠ i → A j ⬝ᵥ y < b j := by
      obtain ⟨z,hz,hnz⟩ := Set.not_subset.mp fun h : Q i ⊆ P => omitA i (h.antisymm (subQ i))
      have gt : b i < A i ⬝ᵥ z := lt_of_not_ge fun bad => hnz ⟨hz.1,fun j => by by_cases hj : j = i; subst j; exact bad; exact hz.2 ⟨j,hj⟩⟩
      let a := (b i-A i ⬝ᵥ x)/(A i ⬝ᵥ z-A i ⬝ᵥ x)
      have den := sub_pos.mpr ((sl i).trans gt)
      have ha : 0 < a := div_pos (sub_pos.mpr (sl i)) den
      have ha' : a < 1 := (div_lt_one den).mpr (by linarith)
      have prod : a*(A i ⬝ᵥ z-A i ⬝ᵥ x) = b i-A i ⬝ᵥ x := div_mul_cancel₀ _ den.ne'
      let y := x+a • (z-x)
      have form (c : ι → ℝ) : c ⬝ᵥ y = c ⬝ᵥ x + a*(c ⬝ᵥ z-c ⬝ᵥ x) := by simp [y,dotProduct_add,dotProduct_smul,dotProduct_sub]
      have tight : A i ⬝ᵥ y = b i := by rw [form,prod]; ring
      have other (j) (hj : j ≠ i) : A j ⬝ᵥ y < b j := by
        rw [form]; nlinarith [mul_pos (sub_pos.mpr ha') (sub_pos.mpr (sl j)),mul_nonneg ha.le (sub_nonneg.mpr (hz.2 ⟨j,hj⟩))]
      exact ⟨y,⟨⟨fun j => by rw [form,hx.1 j,hz.1 j]; ring,fun j => by by_cases h : j = i; subst j; exact tight.le; exact (other j h).le⟩,tight⟩,other⟩
    refine ⟨li,fun i => ?_,fun i j same => ?_⟩
    · obtain ⟨y,hy,other⟩ := pt i
      have ai : A i ≠ 0 := by intro eq; have t := hy.2; change A i ⬝ᵥ y = b i at t; have s := sl i; simp [eq] at t s; linarith
      refine ⟨⟨Or.inr (Or.inr ⟨A i,b i,⟨ai,fun z hz => hz.2 i,⟨y,hy⟩⟩,rfl⟩),⟨y,hy⟩,non i⟩,?_⟩
      intro G hg inc; obtain ⟨j,hj⟩ := proper_row E d A b G hg
      have jy := (hj (inc hy)).2; by_cases h : j = i
      · subst j; exact hj.antisymm inc
      · exact ((other j h).ne jy).elim
    · obtain ⟨y,hy,other⟩ := pt i; by_contra h; exact (other j (Ne.symm h)).ne (show y ∈ F j from same ▸ hy).2
  · rintro ⟨li,fac,inj⟩
    have non (i) : F i ≠ P := (fac i).1.2.2
    obtain ⟨x,hx,sl⟩ := nonstrict non
    refine ⟨non,fun i eq => ?_,fun i eq => ?_⟩
    · have mid (y) (hy : y ∈ F i) (z) (hz : z ∈ F i) : (1/2 : ℝ) • (y+z) ∈ F i := by
        refine ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
        · rw [midpoint_dot,hy.1.1 j,hz.1.1 j]; ring
        · rw [midpoint_dot]; linarith [hy.1.2 j,hz.1.2 j]
        · change A i ⬝ᵥ _ = _; rw [midpoint_dot,show A i ⬝ᵥ y = _ from hy.2,show A i ⬝ᵥ z = _ from hz.2]; ring
      obtain ⟨y,hy,slack⟩ := slack_point A b (F i) (fac i).1.2.1 (fun z hz => hz.1.2) mid
      have other (j : {j // j ≠ i}) : A j ⬝ᵥ y < b j := by
        apply slack; by_contra! no
        have incl : F i ⊆ F j := fun z hz => ⟨hz.1,(hz.1.2 j).antisymm (no z hz)⟩
        exact j.property (inj ((fac i).2 _ (fac j).1 incl))
      obtain ⟨s,hs,hsA⟩ := step_slack (fun j : {j // j ≠ i} => A j) (fun j => b j) y (y-x) other
      have hQ : y+s • (y-x) ∈ Q i := ⟨fun j => by simp [dotProduct_add,dotProduct_smul,dotProduct_sub,hy.1.1 j,hx.1 j],fun j => (hsA j).le⟩
      have bad := (show y+s • (y-x) ∈ P from eq ▸ hQ).2 i
      rw [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul,show A i ⬝ᵥ y = _ from hy.2] at bad
      nlinarith [mul_pos hs (sub_pos.mpr (sl i))]
    · let M : Matrix (Fin p) ι ℝ := E
      have sur : Function.Surjective M.mulVecLin := by
        apply LinearMap.range_eq_top.mp; apply Submodule.eq_top_of_finrank_eq
        change M.rank = _; rw [M.rank_eq_finrank_span_row]; change Module.finrank ℝ (Submodule.span ℝ (Set.range E)) = _; simpa using finrank_span_eq_card li
      obtain ⟨v,hv⟩ := sur (Pi.single i 1)
      obtain ⟨s,hs,hsA⟩ := step_slack A b x v sl
      have val (j) : E j ⬝ᵥ v = (Pi.single i (1:ℝ) : Fin p → ℝ) j := congrFun hv j
      have hU : x+s • v ∈ U i := ⟨fun j => by simp [dotProduct_add,dotProduct_smul,hx.1 j,val,Pi.single_eq_of_ne j.property],fun j => (hsA j).le⟩
      have bad := (show x+s • v ∈ P from eq ▸ hU).1 i
      simp [dotProduct_add,dotProduct_smul,hx.1 i,val] at bad; linarith
