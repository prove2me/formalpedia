-- Prove2me | solution 1 for CombOpt.MatchingPolytope.proposition_6_16
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:52:34.82617+00:00
-- url     : https://prove2.me/submissions/30c54307-4596-4ba9-bb52-4e1b2d6b611a

import Mathlib
import Definitions.hex_61.hex_d4.Def_CombOpt_MatchingPolytope_IsPolyhedron
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_d5.hex_2e.Def_CombOpt_MatchingPolytope_IsProperFace
import Definitions.hex_9a.hex_6f.Def_CombOpt_MatchingPolytope_IsFacet
import Definitions.hex_8d.hex_2e.Def_CombOpt_MatchingPolytope_AffinelyIndependent
import Definitions.hex_9b.hex_aa.Def_CombOpt_MatchingPolytope_dim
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


open CombOpt.MatchingPolytope Set Submodule
open scoped Matrix

private def homPt {ι : Type*} (x : ι → ℝ) : ℝ × (ι → ℝ) := (1,x)
private abbrev pointSpan {ι : Type*} (S : Set (ι → ℝ)) := Submodule.span ℝ (homPt '' S)
private lemma dim_indep {ι : Type*} (X : Finset (ι → ℝ)) : AffinelyIndependent X ↔ LinearIndepOn ℝ homPt (X : Set (ι → ℝ)) := by
  classical
  change _ ↔ LinearIndependent ℝ (fun i : X => homPt i.val)
  rw [Fintype.linearIndependent_iff]
  have eq (c : (ι → ℝ) → ℝ) : ∑ i : X, c i.val • homPt i.val = (∑ i ∈ X, c i, ∑ i ∈ X, c i • i) := by
    rw [← X.sum_attach c,← X.sum_attach (fun i => c i • i)]
    apply Prod.ext
    · change (AddMonoidHom.fst ℝ (ι → ℝ)) _ = _; rw [map_sum]; simp [homPt,Finset.univ_eq_attach]
    · change (AddMonoidHom.snd ℝ (ι → ℝ)) _ = _; rw [map_sum]; simp [homPt,Finset.univ_eq_attach]
  constructor
  · intro h g hg i; let c (x : ι → ℝ) : ℝ := if hx : x ∈ X then g ⟨x,hx⟩ else 0
    have t := eq c; simp only [c, dif_pos (Subtype.prop _)] at t; rw [hg] at t
    simpa [c] using h c (congrArg Prod.snd t).symm (congrArg Prod.fst t).symm i.val i.property
  · intro h c hv hs x hx; apply h (fun i => c i.val) _ ⟨x,hx⟩; rw [eq,hv,hs]; rfl

private lemma rank_dim {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) : dim S = (Module.finrank ℝ (pointSpan S) : ℤ)-1 := by
  classical
  have rankX (X : Finset (ι → ℝ)) (hx : AffinelyIndependent X) : Module.finrank ℝ (pointSpan (X : Set (ι → ℝ))) = X.card := by
    have hi := (dim_indep X).mp hx; have hh := finrank_span_eq_card hi
    have er : Set.range (fun i : X => homPt i.val) = homPt '' (X : Set _) := by ext z; simp
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : X => homPt i.val))) = _ at hh
    rw [er] at hh; exact hh.trans (Fintype.card_coe X)
  have mono {S T : Set (ι → ℝ)} (h : S ⊆ T) : pointSpan S ≤ pointSpan T := Submodule.span_mono (Set.image_mono h)
  have upper (k) (hk : ∃ X : Finset (ι → ℝ), (X : Set _) ⊆ S ∧ AffinelyIndependent X ∧ X.card = k) : k ≤ Module.finrank ℝ (pointSpan S) := by
    obtain ⟨X,hX,hi,rfl⟩ := hk; rw [← rankX X hi]; exact Submodule.finrank_mono (mono hX)
  obtain ⟨b,hb,_,covers,ind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty (R := ℝ) (v := @homPt ι)) (Set.empty_subset S)
  haveI : Finite b := ind.finite
  let X := b.toFinite.toFinset
  have eX : (X : Set _) = b := by simp [X]
  have eq : pointSpan S = pointSpan b := le_antisymm (Submodule.span_le.mpr covers) (mono hb)
  have hi := (dim_indep X).mpr (eX.symm ▸ ind)
  have k : X.card = Module.finrank ℝ (pointSpan S) := by rw [← rankX X hi,eX,eq]
  have attain : ∃ Y : Finset (ι → ℝ), (Y : Set _) ⊆ S ∧ AffinelyIndependent Y ∧ Y.card = Module.finrank ℝ (pointSpan S) := ⟨X,eX.symm ▸ hb,hi,k⟩
  unfold dim; congr 2; apply le_antisymm
  · apply csSup_le; exact ⟨_,attain⟩; exact upper
  · apply le_csSup; exact ⟨_,upper⟩; exact attain

open Matrix Filter Topology

private lemma tight_span {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) (a : ι → ℝ) (b : ℝ) (ha : ∀ x ∈ S, a ⬝ᵥ x = b) (x : ℝ × (ι → ℝ)) (hx : x ∈ pointSpan S) : a ⬝ᵥ x.2 = b*x.1 := by
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨p,hp,rfl⟩ := hz; simpa [homPt] using ha p hp
  | zero => simp
  | add z w _ _ hz hw => simp [dotProduct_add,hz,hw,mul_add]
  | smul r z _ hz => simp [dotProduct_smul,hz]; ring

private lemma face_data {ι : Type*} [Fintype ι] {P F : Set (ι → ℝ)} (h : IsProperFace P F) : ∃ w t, IsSupportingHyperplane P w t ∧ F = P ∩ {x | w ⬝ᵥ x = t} := by
  rcases h.1 with he|he|he; exact (h.2.1.ne_empty he).elim; exact (h.2.2 he).elim; exact he

private lemma dim_lt_overface {ι : Type*} [Fintype ι] {P F G : Set (ι → ℝ)} (hf : IsProperFace P F) (hfg : F ⊂ G) (hgp : G ⊆ P) : dim F < dim G := by
  obtain ⟨w,t,_,eq⟩ := face_data hf
  obtain ⟨z,hz,hz'⟩ := Set.exists_of_ssubset hfg
  have lt : pointSpan F < pointSpan G := by
    apply lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hfg.le)); intro he
    have hm : homPt z ∈ pointSpan G := Submodule.subset_span ⟨_,hz,rfl⟩
    change pointSpan F = pointSpan G at he; rw [← he] at hm; have ht := tight_span F w t (fun x hx => (eq ▸ hx : x ∈ P ∩ {a | w ⬝ᵥ a = t}).2) _ hm
    apply hz'; rw [eq]; exact ⟨hgp hz,by simpa [homPt] using ht⟩
  have hh := Submodule.finrank_lt_finrank_of_lt lt
  rw [rank_dim,rank_dim]; omega

theorem solution {ι : Type*} [Fintype ι] (P F : Set (ι → ℝ)) (hP : IsPolyhedron P) (hF : IsProperFace P F) : IsFacet P F ↔ dim F = dim P - 1 := by
  classical
  obtain ⟨w,t,hw,eq⟩ := face_data hF
  have sub : F ⊆ P := eq ▸ inter_subset_left
  have dlt := dim_lt_overface hF (sub.ssubset_of_ne hF.2.2) Subset.rfl
  constructor
  · intro facet; obtain ⟨m,A₀,b₀,pEq⟩ := hP
    let A : Option (Fin m) → ι → ℝ := fun i => i.elim w A₀
    let b : Option (Fin m) → ℝ := fun i => i.elim t b₀
    have rows (x) : x ∈ P ↔ ∀ i, A i ⬝ᵥ x ≤ b i := by
      constructor
      · intro hx i; cases i with
        | none => exact hw.2.1 hx
        | some j => rw [pEq] at hx; exact hx j
      · intro h; rw [pEq]; exact fun i => h (some i)
    have midP (x) (hx : x ∈ P) (y) (hy : y ∈ P) : (1/2 : ℝ) • (x+y) ∈ P := by apply (rows _).2; intro i; rw [midpoint_dot]; linarith [(rows x).1 hx i,(rows y).1 hy i]
    obtain ⟨x,hx,sx⟩ := slack_point A b F hF.2.1 (fun z hz => (rows z).1 (sub hz)) (by
      intro u hu v hv; rw [eq] at hu hv ⊢; refine ⟨midP _ hu.1 _ hv.1,?_⟩; change w ⬝ᵥ _ = t; rw [midpoint_dot,show w ⬝ᵥ u = t from hu.2,show w ⬝ᵥ v = t from hv.2]; ring)
    obtain ⟨y,hy,sy⟩ := slack_point A b P (hF.2.1.mono sub) (fun z hz => (rows z).1 hz) midP
    have rowx (i) := (rows x).1 (sub hx) i
    have rowy (i) := (rows y).1 hy i
    let active := Finset.univ.filter (fun i => A i ⬝ᵥ x = b i ∧ A i ⬝ᵥ y < b i)
    have hm (i) : i ∈ active ↔ A i ⬝ᵥ x = b i ∧ A i ⬝ᵥ y < b i := by simp [active]
    have nonempty : active.Nonempty := by
      obtain ⟨u,hu,hn⟩ := Set.exists_of_ssubset (sub.ssubset_of_ne hF.2.2)
      refine ⟨none,(hm _).2 ⟨(eq ▸ hx : x ∈ P ∩ {a | w ⬝ᵥ a = t}).2,sy none ⟨u,hu,?_⟩⟩⟩
      apply lt_of_le_of_ne ((rows u).1 hu none); intro he; apply hn; rw [eq]; exact ⟨hu,he⟩
    let L := pointSpan F ⊔ Submodule.span ℝ {homPt y}
    have contain : pointSpan P ≤ L := by
      apply Submodule.span_le.mpr; rintro _ ⟨z,hz,rfl⟩
      let ratio (i) := (b i-A i ⬝ᵥ z)/(b i-A i ⬝ᵥ y)
      obtain ⟨j,hj,hmin⟩ := active.exists_min_image ratio nonempty
      let k := ratio j
      let d := z-x-k • (y-x)
      have dir (i) : A i ⬝ᵥ d = A i ⬝ᵥ z - A i ⬝ᵥ x - k*(A i ⬝ᵥ y-A i ⬝ᵥ x) := by simp [d,dotProduct_sub,dotProduct_smul]
      have den (i) (hi : i ∈ active) : 0 < b i - A i ⬝ᵥ y := sub_pos.mpr ((hm i).mp hi).2
      have sign (i) (tight : A i ⬝ᵥ x = b i) : A i ⬝ᵥ d ≤ 0 := by
        rw [dir,tight]; by_cases slack : A i ⬝ᵥ y < b i
        · have act := (hm i).2 ⟨tight,slack⟩; have hh := (le_div_iff₀ (den i act)).mp (hmin i act); linarith only [hh]
        · have e := le_antisymm (rowy i) (not_lt.mp slack); rw [e]; linarith [(rows z).1 hz i]
      have dj : A j ⬝ᵥ d = 0 := by
        have hh : k * (b j-A j ⬝ᵥ y) = b j-A j ⬝ᵥ z := div_mul_cancel₀ _ (den j hj).ne'; rw [dir,((hm j).mp hj).1]; linarith only [hh]
      obtain ⟨s,hs,small⟩ := step_slack (fun i : {i // A i ⬝ᵥ x < b i} => A i.val) (fun i => b i.val) x d (fun i => i.property)
      let q := x+s • d
      have qp : q ∈ P := by
        apply (rows _).2; intro i; by_cases hi : A i ⬝ᵥ x < b i
        · exact (small ⟨i,hi⟩).le
        · have ti := le_antisymm (rowx i) (not_lt.mp hi); simp only [q,dotProduct_add,dotProduct_smul,smul_eq_mul,ti]; linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sign i ti)]
      let G := P ∩ {u | A j ⬝ᵥ u = b j}
      have fg : F ⊆ G := by
        intro u hu; refine ⟨sub hu,le_antisymm ((rows _).1 (sub hu) j) (le_of_not_gt fun hn => ?_)⟩; exact (((hm j).mp hj).1.not_lt (sx j ⟨_,hu,hn⟩))
      have nz : A j ≠ 0 := by intro e; have h := (hm j).mp hj; simp [e] at h; linarith [h.1,h.2]
      have proper : IsProperFace P G := by
        refine ⟨?_,⟨x,fg hx⟩,?_⟩
        · right; right; exact ⟨A j,b j,⟨nz,fun u hu => (rows u).1 hu j,⟨x,fg hx⟩⟩,rfl⟩
        · intro he; have yy : y ∈ G := he ▸ hy; exact ((hm j).mp hj).2.ne yy.2
      have qf : q ∈ F := by rw [← facet.2 G proper fg]; exact ⟨qp,by simp [q,dotProduct_add,dotProduct_smul,dj,((hm j).mp hj).1]⟩
      have xx : homPt x ∈ L := (show pointSpan F ≤ L from le_sup_left) (Submodule.subset_span ⟨_,hx,rfl⟩)
      have qq : homPt q ∈ L := (show pointSpan F ≤ L from le_sup_left) (Submodule.subset_span ⟨_,qf,rfl⟩)
      have yy : homPt y ∈ L := (show Submodule.span ℝ {homPt y} ≤ L from le_sup_right) (Submodule.subset_span (Set.mem_singleton _))
      have ident : homPt z = homPt x + s⁻¹ • (homPt q - homPt x) + k • (homPt y - homPt x) := by
        apply Prod.ext; · simp [homPt]
        · change z = x + s⁻¹ • (x+s • (z-x-k • (y-x))-x) + k • (y-x); rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]; abel
      rw [ident]; exact L.add_mem (L.add_mem xx (L.smul_mem _ (L.sub_mem qq xx))) (L.smul_mem _ (L.sub_mem yy xx))
    have yn : homPt y ≠ 0 := by intro e; exact one_ne_zero (congrArg Prod.fst e)
    have bound := Submodule.finrank_mono contain
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (pointSpan F) (Submodule.span ℝ {homPt y}); rw [finrank_span_singleton yn] at hd
    change Module.finrank ℝ (pointSpan P) ≤ Module.finrank ℝ ↥(pointSpan F ⊔ Submodule.span ℝ {homPt y}) at bound
    rw [rank_dim,rank_dim] at dlt ⊢; omega
  · intro he; refine ⟨hF,?_⟩; intro G hg fg; by_contra ne
    have gs : G ⊆ P := by obtain ⟨w,t,_,eq⟩ := face_data (P := P) (F := G) hg; rw [eq]; exact inter_subset_left
    have lt := dim_lt_overface hF (fg.ssubset_of_ne (Ne.symm ne)) gs
    have lt' := dim_lt_overface hg (gs.ssubset_of_ne hg.2.2) Subset.rfl; omega
