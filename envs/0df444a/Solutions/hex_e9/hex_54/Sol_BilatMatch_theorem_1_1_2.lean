-- Prove2me | solution 2 for BilatMatch.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:08:31.745131+00:00
-- url     : https://prove2.me/submissions/6e5348ee-546e-4dc0-9013-031dbeb40a6a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4e.hex_45.Thm_BilatMatch_lemma_B_6
import Theorems.hex_30.hex_bf.Thm_BilatMatch_lemma_B_9
import Theorems.hex_d1.hex_d2.Thm_BilatMatch_theorem_3_2
import Theorems.hex_85.hex_97.Thm_BilatMatch_theorem_3_5
import Theorems.hex_18.hex_d6.Thm_BilatMatch_proposition_3_7
import Mathlib
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses

section
open MeasureTheory
namespace BilatMatch

/-- A finite grid quantizer only uses the finite vector of threshold comparisons. -/
theorem bm_meas_floor (G : Finset ℝ) : Measurable (floorTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sSup {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => g.val ≤ t) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Ici
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sSup {x : ℝ | x ∈ G ∧ x ≤ t} = sSup {x : ℝ | ∃ g : G, x = g.val ∧ g.val ≤ t}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_meas_ceil (G : Finset ℝ) : Measurable (ceilTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sInf {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => t ≤ g.val) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Iic
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sInf {x : ℝ | x ∈ G ∧ t ≤ x} = sInf {x : ℝ | ∃ g : G, x = g.val ∧ t ≤ g.val}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_floor_le (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) : floorTo (G : Set ℝ) t ≤ t :=
  csSup_le (by simpa only [Set.nonempty_def, Set.mem_ofPred_eq, Finset.mem_coe] using h)
    (fun _ hx => hx.2)

theorem bm_floor_grid (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) :
    floorTo (G : Set ℝ) t ∈ G := by
  classical
  let T := G.filter (· ≤ t)
  have ht : T.Nonempty := by simpa [T, Finset.Nonempty, and_assoc] using h
  have hmax := Finset.max'_mem T ht
  have hEq : floorTo (G : Set ℝ) t = T.max' ht := by
    refine IsGreatest.csSup_eq ?_
    · exact ⟨Finset.mem_filter.mp hmax, fun x hx => Finset.le_max' T x (Finset.mem_filter.mpr hx)⟩
  rw [hEq]
  exact (Finset.mem_filter.mp hmax).1

theorem bm_floor_finiteSupport (G : Finset ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ t ∂μ, ∃ g ∈ G, g ≤ t) : IsFiniteSupport (μ.map (floorTo (G : Set ℝ))) := by
  have hm := bm_meas_floor G
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,G,?_⟩
  rw [Measure.map_apply hm G.finite_toSet.measurableSet.compl]
  exact mem_ae_iff.mp (h.mono fun t ht => bm_floor_grid G t ht)

end BilatMatch
end

section
open MeasureTheory
open scoped ENNReal
namespace BilatMatch

theorem bm_atoms_subset {μ : Measure ℝ} {D : Set ℝ} (hD : μ Dᶜ = 0) :
    atoms μ ⊆ D := by
  intro x hx
  by_contra h
  exact hx.ne' (measure_mono_null (Set.singleton_subset_iff.mpr h) hD)

theorem bm_finite_atoms {μ : Measure ℝ} (hμ : IsFiniteSupport μ) :
    (atoms μ).Finite ∧ (∀ᵐ t ∂μ, t ∈ atoms μ) := by
  classical
  obtain ⟨hprob,s,hs⟩ := hμ
  refine ⟨s.finite_toSet.subset (bm_atoms_subset hs), ?_⟩
  have ha (x : s) : ∀ᵐ t ∂μ, t = x.val → x.val ∈ atoms μ := by
    by_cases h : μ {x.val} = 0
    · have hne : ∀ᵐ t ∂μ, t ≠ x.val := by simpa [ae_iff] using h
      exact hne.mono fun _ ht h' => (ht h').elim
    · exact ae_of_all _ (fun _ _ => pos_of_ne_zero h)
  filter_upwards [mem_ae_iff.mpr hs, ae_all_iff.mpr ha] with t ht hall
  exact hall ⟨t,ht⟩ rfl

theorem bm_not_regular_finite {μ : Measure ℝ} (hμ : IsFiniteSupport μ) {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : False := by
  obtain ⟨_,s,hs⟩ := hμ
  obtain ⟨hlu,hf,_,hpos,hμeq⟩ := hr
  rw [hμeq, Measure.add_apply] at hs
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have hnull : (ν.withDensity (fun t => ENNReal.ofReal (f t))) (s : Set ℝ)ᶜ = 0 := (add_eq_zero.mp hs).2
  have hsae := (ae_withDensity_iff hf.ennreal_ofReal).mp (mem_ae_iff.mpr hnull)
  have hseq : ν (s : Set ℝ) = 0 := by
    rw [Measure.restrict_apply s.finite_toSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left (s.finite_toSet.countable.measure_zero volume)
  have hns : ∀ᵐ t ∂ν, t ∉ s := by
    exact (show (s : Set ℝ)ᶜ ∈ ae ν from mem_ae_iff.mpr (by simpa using hseq))
  have hv : ν ≠ 0 := by
    dsimp only [ν]
    rw [Ne, Measure.restrict_eq_zero]
    simp [Real.volume_Ioo, hlu]
  have : NeZero ν := ⟨hv⟩
  have hfalse : ∀ᵐ _ ∂ν, False := by
    filter_upwards [hsae,hpos,hns] with t hx hp hn
    exact hn (hx (ENNReal.ofReal_pos.mpr hp).ne')
  exact hfalse.exists.elim fun _ hf => hf

theorem bm_buyer_atoms_domain {μ : Measure ℝ} {D : Set ℝ}
    (hμ : IsFiniteSupport μ) (hD : IsNaturalDomain μ D) : D = atoms μ := by
  rcases hD with ⟨_,hd⟩ | ⟨_,_,_,hr,_⟩
  · exact hd
  · exact (bm_not_regular_finite hμ hr).elim

theorem bm_interval_ae {μ : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : ∀ᵐ t ∂μ, t ∈ Set.Icc l u := by
  obtain ⟨hlu,_,_,_,heq⟩ := hr
  rw [heq, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hlu.le]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2.le⟩)

end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Push each independent prior forward under its own reporting map. -/
noncomputable def bmMapped (I : Market B S) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) : Market B S :=
  { I with buyerLaw := fun i => (I.buyerLaw i).map (f i), sellerLaw := fun j => (I.sellerLaw j).map (g j) }

def bmMapProfile (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) (θ : Profile B S) : Profile B S :=
  (fun i => f i (θ.1 i), fun j => g j (θ.2 j))

theorem bm_map_preserving (I : Market B S) (hI : I.IsValid) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) :
    MeasurePreserving (bmMapProfile f g) (typeMeasure I) (typeMeasure (bmMapped I f g)) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hb : MeasurePreserving (fun (x : B → ℝ) i => f i (x i))
      (Measure.infinitePi I.buyerLaw) (Measure.infinitePi fun i => (I.buyerLaw i).map (f i)) :=
    ⟨measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i),
      Measure.infinitePi_map_pi I.buyerLaw hf⟩
  have hs : MeasurePreserving (fun (x : S → ℝ) j => g j (x j))
      (Measure.infinitePi I.sellerLaw) (Measure.infinitePi fun j => (I.sellerLaw j).map (g j)) :=
    ⟨measurable_pi_lambda _ fun j => (hg j).comp (measurable_pi_apply j),
      Measure.infinitePi_map_pi I.sellerLaw hg⟩
  exact hb.prod hs
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

variable {B S : Type*} [Fintype B] [Fintype S]

/-- A choice of active real reports and a report translation for every agent. -/
structure ReportTranslation (B S : Type*) where
  f : B → ℝ → ℝ
  g : S → ℝ → ℝ
  mf : ∀ i, Measurable (f i)
  mg : ∀ j, Measurable (g j)
  P : B → Set ℝ
  Q : S → Set ℝ
  mP : ∀ i, MeasurableSet (P i)
  mQ : ∀ j, MeasurableSet (Q j)

namespace ReportTranslation
variable (T : ReportTranslation B S)

def active : Set (Profile B S) := fun θ => (∀ i, θ.1 i ∈ T.P i) ∧ ∀ j, θ.2 j ∈ T.Q j

theorem active_meas : MeasurableSet T.active := by
  change MeasurableSet ({θ : Profile B S | ∀ i, θ.1 i ∈ T.P i} ∩ {θ | ∀ j, θ.2 j ∈ T.Q j})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (T.mP i).preimage ((measurable_pi_apply i).comp measurable_fst))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => (T.mQ j).preimage ((measurable_pi_apply j).comp measurable_snd))

omit [Fintype B] [Fintype S] in
theorem profile_meas : Measurable (bmMapProfile T.f T.g) := by
  unfold bmMapProfile
  exact (measurable_pi_lambda _ (fun i => (T.mf i).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (measurable_pi_lambda _ (fun j => (T.mg j).comp ((measurable_pi_apply j).comp measurable_snd)))

omit [Fintype B] [Fintype S] in
private theorem empty_mem {I : Market B S} (hI : I.IsValid) : (∅ : Set (B × S)) ∈ I.family := by
  obtain ⟨M, hM⟩ := hI.family_nonempty
  exact hI.family_downward M hM _ (Set.empty_subset _)

open Classical in
noncomputable def lift (I J : Market B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) : Mechanism I where
  alloc := fun θ ω => if θ ∈ T.active then A.alloc (bmMapProfile T.f T.g θ) ω else ∅
  alloc_mem := by
    intro θ ω
    split_ifs
    · exact hF ▸ A.alloc_mem _ _
    · exact empty_mem hI
  alloc_meas := by
    intro e
    have h := (A.alloc_meas e).preimage ((T.profile_meas.comp measurable_fst).prodMk measurable_snd)
    have hact : MeasurableSet {p : Profile B S × unitInterval | p.1 ∈ T.active} := T.active_meas.preimage measurable_fst
    convert hact.inter h using 1
    ext ⟨θ,ω⟩
    by_cases ht : θ ∈ T.active <;> simp [ht]
  pay := fun θ u => if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0
  pay_meas := fun u => Measurable.ite T.active_meas ((A.pay_meas u).comp T.profile_meas) measurable_const

variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)

open Classical in
theorem pay_eq (θ : Profile B S) (u : B ⊕ S) :
    (T.lift I J hI hF A).pay θ u =
      if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0 := rfl

open Classical in
theorem x_eq (θ : Profile B S) (e : B × S) :
    (T.lift I J hI hF A).x e θ =
      if θ ∈ T.active then A.x e (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.x, lift, ht]

open Classical in
theorem xB_eq (θ : Profile B S) (i : B) :
    (T.lift I J hI hF A).xB i θ =
      if θ ∈ T.active then A.xB i (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xB, x_eq, ht]

open Classical in
theorem xS_eq (θ : Profile B S) (j : S) :
    (T.lift I J hI hF A).xS j θ =
      if θ ∈ T.active then A.xS j (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xS, x_eq, ht]

omit [Fintype B] [Fintype S] in
theorem updateB_active {θ : Profile B S} (hθ : θ ∈ T.active) (i : B) (r : ℝ) :
    updateBuyer θ i r ∈ T.active ↔ r ∈ T.P i := by
  classical
  constructor
  · rintro ⟨h,_⟩
    simpa [updateBuyer] using h i
  · intro hr
    refine ⟨?_,hθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using hθ.1 k

omit [Fintype B] [Fintype S] in
theorem updateS_active {θ : Profile B S} (hθ : θ ∈ T.active) (j : S) (r : ℝ) :
    updateSeller θ j r ∈ T.active ↔ r ∈ T.Q j := by
  classical
  constructor
  · rintro ⟨_,h⟩
    simpa [updateSeller] using h j
  · intro hr
    refine ⟨hθ.1,?_⟩
    intro k
    by_cases h : k = j
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using hθ.2 k

omit [Fintype B] [Fintype S] in
theorem map_updateB (θ : Profile B S) (i : B) (r : ℝ) :
    bmMapProfile T.f T.g (updateBuyer θ i r) =
      updateBuyer (bmMapProfile T.f T.g θ) i (T.f i r) := by
  classical
  apply Prod.ext
  · funext k
    by_cases h : k = i
    · subst k
      simp [bmMapProfile, updateBuyer]
    · simp [bmMapProfile, updateBuyer, Function.update_of_ne h]
  · rfl

omit [Fintype B] [Fintype S] in
theorem map_updateS (θ : Profile B S) (j : S) (r : ℝ) :
    bmMapProfile T.f T.g (updateSeller θ j r) =
      updateSeller (bmMapProfile T.f T.g θ) j (T.g j r) := by
  classical
  apply Prod.ext
  · rfl
  · funext k
    by_cases h : k = j
    · subst k
      simp [bmMapProfile, updateSeller]
    · simp [bmMapProfile, updateSeller, Function.update_of_ne h]

end ReportTranslation
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

open Classical in
/-- A translated one-agent menu, including the opt-out outcome with zero utility. -/
structure ReportRule (μ : Measure ℝ) (truth : ℝ → ℝ) (util : ℝ → ℝ → ℝ) where
  map : ℝ → ℝ
  active : Set ℝ
  map_meas : Measurable map
  active_meas : MeasurableSet active
  ae_active : ∀ᵐ t ∂μ, t ∈ active
  ae_map : map =ᵐ[μ] truth
  ic : ∀ t r, (if r ∈ active then util t (map r) else 0) ≤
    if t ∈ active then util t (map t) else 0
  ir : ∀ t, 0 ≤ if t ∈ active then util t (map t) else 0

end BilatMatch

namespace BilatMatch
open Classical in
noncomputable def makeRule {μ : Measure ℝ} {truth : ℝ → ℝ} {util : ℝ → ℝ → ℝ}
    (f : ℝ → ℝ) (P D : Set ℝ) (mf : Measurable f) (mP : MeasurableSet P)
    (pa : ∀ᵐ t ∂μ, t ∈ P) (fa : f =ᵐ[μ] truth) (hd : ∀ t ∈ P, f t ∈ D)
    (hu : ∀ t, (t ∈ P → 0 ≤ util t (f t) ∧ ∀ r ∈ D, util t r ≤ util t (f t)) ∧
      (t ∉ P → ∀ r ∈ D, util t r ≤ 0)) : ReportRule μ truth util where
  map := f
  active := P
  map_meas := mf
  active_meas := mP
  ae_active := pa
  ae_map := fa
  ic := by
    intro t r
    by_cases ht : t ∈ P <;> by_cases hr : r ∈ P
    · exact (if_pos hr).trans_le <| ((hu t).1 ht).2 _ (hd r hr) |>.trans_eq (if_pos ht).symm
    · simpa only [if_neg hr, if_pos ht] using ((hu t).1 ht).1
    · simpa only [if_pos hr, if_neg ht] using (hu t).2 ht _ (hd r hr)
    · simp [ht,hr]
  ir := by
    intro t
    by_cases ht : t ∈ P
    · simpa only [if_pos ht] using ((hu t).1 ht).1
    · simp [ht]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

noncomputable def bmBuyUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  t * q r - buyerEnvelopePay (D : Set ℝ) q r

/-- On adjacent grid points, the envelope makes the buyer indifferent at the upper endpoint. -/
theorem bm_buyer_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hnext : ∀ z ∈ D, d < z → s ≤ z) :
    bmBuyUtil D q s d = bmBuyUtil D q s s := by
  classical
  have hsuc : succIn (D : Set ℝ) d = s :=
    (show IsLeast {z : ℝ | z ∈ D ∧ d < z} s from ⟨⟨hs,hds⟩,fun z hz => hnext z hz.1 hz.2⟩).csInf_eq
  let small : Set ℝ := {z | z ∈ D ∧ z < d}
  have hsets : {z : ℝ | z ∈ D ∧ z < s} = insert d small := by
    ext z
    change (z ∈ D ∧ z < s) ↔ z = d ∨ (z ∈ D ∧ z < d)
    constructor
    · rintro ⟨hz,hzs⟩
      by_cases h : z = d
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hdz => (not_le_of_gt hzs) (hnext z hz (lt_of_le_of_ne hdz (Ne.symm h)))⟩
    · rintro (rfl|⟨hz,hzd⟩)
      · exact ⟨hd,hds⟩
      · exact ⟨hz,hzd.trans hds⟩
  have hnot : d ∉ small := fun h => lt_irrefl d h.2
  have hfin : small.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : buyerRent (D : Set ℝ) q s = (s-d)*q d + buyerRent (D : Set ℝ) q d := by
    simp only [buyerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ z < s}, (succIn (D : Set ℝ) z - z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hsuc]
    rfl
  unfold bmBuyUtil buyerEnvelopePay
  linarith only [hr]

theorem bm_floor_menu (D : Finset ℝ) (q : ℝ → ℝ) (hn : ∀ d ∈ D, 0 ≤ q d)
    (hm : MonotoneOn q (D : Set ℝ))
    (hic : ∀ d ∈ D, ∀ r ∈ D, bmBuyUtil D q d r ≤ bmBuyUtil D q d d)
    (hir : ∀ d ∈ D, 0 ≤ bmBuyUtil D q d d) (t : ℝ) :
    ((∃ d ∈ D, d ≤ t) → 0 ≤ bmBuyUtil D q t (floorTo (D : Set ℝ) t) ∧
      ∀ r ∈ D, bmBuyUtil D q t r ≤ bmBuyUtil D q t (floorTo (D : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ D, d ≤ t) → ∀ r ∈ D, bmBuyUtil D q t r ≤ 0) := by
  classical
  constructor
  · rintro ⟨a,ha,hat⟩
    let lower := D.filter (· ≤ t)
    have hne : lower.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
    let d := lower.max' hne
    have hd := Finset.mem_filter.mp (lower.max'_mem hne)
    have hmax : ∀ r ∈ D, r ≤ t → r ≤ d := fun r hr hrt => lower.le_max' r (Finset.mem_filter.mpr ⟨hr,hrt⟩)
    have hfloor : floorTo (D : Set ℝ) t = d :=
      (show IsGreatest {z : ℝ | z ∈ D ∧ z ≤ t} d from ⟨hd, fun z hz => hmax z hz.1 hz.2⟩).csSup_eq
    rw [hfloor]
    constructor
    · have h1 := hir d hd.1
      have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (hn d hd.1)
      unfold bmBuyUtil at *
      nlinarith only [h1,h2]
    · intro r hr
      by_cases hrd : r ≤ d
      · have h1 := hic d hd.1 r hr
        have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (hm hr hd.1 hrd))
        unfold bmBuyUtil at *
        nlinarith only [h1,h2]
      · let upper := D.filter (d < ·)
        have hu : upper.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hrd⟩⟩
        let s := upper.min' hu
        have hs := Finset.mem_filter.mp (upper.min'_mem hu)
        have hnext : ∀ z ∈ D, d < z → s ≤ z := fun z hz hdz => upper.min'_le z (Finset.mem_filter.mpr ⟨hz,hdz⟩)
        have hts : t ≤ s := le_of_not_ge fun hst => (not_le_of_gt hs.2) (hmax s hs.1 hst)
        have h1 := hic s hs.1 r hr
        rw [← bm_buyer_adjacent D q hd.1 hs.1 hs.2 hnext] at h1
        have h2 := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hm hd.1 hr (le_of_not_ge hrd)))
        unfold bmBuyUtil at *
        nlinarith only [h1,h2]
  · intro h r hr
    let m := D.min' ⟨r,hr⟩
    have hmin : m ∈ D := D.min'_mem _
    have htm : t ≤ m := le_of_not_ge fun hmt => h ⟨m,hmin,hmt⟩
    have hempty : {z : ℝ | z ∈ D ∧ z < m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => (not_le_of_gt hz.2) (D.min'_le _ hz.1)
    have hz : bmBuyUtil D q m m = 0 := by
      simp [bmBuyUtil,buyerEnvelopePay,buyerRent,D.finite_toSet,hempty]
    have h1 := hic m hmin r hr
    rw [hz] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr htm) (hn r hr)
    unfold bmBuyUtil at *
    nlinarith only [h1,h2]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

noncomputable def bmSellUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(t * q r) - sellerEnvelopePay (D : Set ℝ) q r

/-- For adjacent costs, reporting the upper endpoint or the lower gives the same utility at the lower endpoint. -/
theorem bm_seller_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hprev : ∀ z ∈ D, z < s → z ≤ d) :
    bmSellUtil D q d s = bmSellUtil D q d d := by
  classical
  have hpred : predIn (D : Set ℝ) s = d :=
    (show IsGreatest {z : ℝ | z ∈ D ∧ z < s} d from ⟨⟨hd,hds⟩,fun z hz => hprev z hz.1 hz.2⟩).csSup_eq
  let upper : Set ℝ := {z | z ∈ D ∧ s < z}
  have hsets : {z : ℝ | z ∈ D ∧ d < z} = insert s upper := by
    ext z
    change (z ∈ D ∧ d < z) ↔ z = s ∨ (z ∈ D ∧ s < z)
    constructor
    · rintro ⟨hz,hdz⟩
      by_cases h : z = s
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hzs => (not_le_of_gt hdz) (hprev z hz (lt_of_le_of_ne hzs h))⟩
    · rintro (rfl|⟨hz,hsz⟩)
      · exact ⟨hs,hds⟩
      · exact ⟨hz,hds.trans hsz⟩
  have hnot : s ∉ upper := fun h => lt_irrefl s h.2
  have hfin : upper.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : sellerRent (D : Set ℝ) q d = (s-d)*q s + sellerRent (D : Set ℝ) q s := by
    simp only [sellerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ d < z}, (z - predIn (D : Set ℝ) z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hpred]
    rfl
  unfold bmSellUtil sellerEnvelopePay
  linarith only [hr]

theorem bm_ceil_menu (D : Finset ℝ) (q : ℝ → ℝ) (hn : ∀ d ∈ D, 0 ≤ q d)
    (hm : AntitoneOn q (D : Set ℝ))
    (hic : ∀ d ∈ D, ∀ r ∈ D, bmSellUtil D q d r ≤ bmSellUtil D q d d)
    (hir : ∀ d ∈ D, 0 ≤ bmSellUtil D q d d) (t : ℝ) :
    ((∃ d ∈ D, t ≤ d) → 0 ≤ bmSellUtil D q t (ceilTo (D : Set ℝ) t) ∧
      ∀ r ∈ D, bmSellUtil D q t r ≤ bmSellUtil D q t (ceilTo (D : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ D, t ≤ d) → ∀ r ∈ D, bmSellUtil D q t r ≤ 0) := by
  classical
  constructor
  · rintro ⟨a,ha,hat⟩
    let upper := D.filter (t ≤ ·)
    have hne : upper.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
    let d := upper.min' hne
    have hd := Finset.mem_filter.mp (upper.min'_mem hne)
    have hmin : ∀ r ∈ D, t ≤ r → d ≤ r := fun r hr hrt => upper.min'_le r (Finset.mem_filter.mpr ⟨hr,hrt⟩)
    have hceil : ceilTo (D : Set ℝ) t = d :=
      (show IsLeast {z : ℝ | z ∈ D ∧ t ≤ z} d from ⟨hd, fun z hz => hmin z hz.1 hz.2⟩).csInf_eq
    rw [hceil]
    constructor
    · have h1 := hir d hd.1
      have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (hn d hd.1)
      unfold bmSellUtil at *
      nlinarith only [h1,h2]
    · intro r hr
      by_cases hrd : d ≤ r
      · have h1 := hic d hd.1 r hr
        have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (hm hd.1 hr hrd))
        unfold bmSellUtil at *
        nlinarith only [h1,h2]
      · let lower := D.filter (· < d)
        have hu : lower.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hrd⟩⟩
        let s := lower.max' hu
        have hs := Finset.mem_filter.mp (lower.max'_mem hu)
        have hprev : ∀ z ∈ D, z < d → z ≤ s := fun z hz hdz => lower.le_max' z (Finset.mem_filter.mpr ⟨hz,hdz⟩)
        have hts : s ≤ t := le_of_not_ge fun hst => (not_le_of_gt hs.2) (hmin s hs.1 hst)
        have h1 := hic s hs.1 r hr
        rw [← bm_seller_adjacent D q hs.1 hd.1 hs.2 hprev] at h1
        have h2 := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hm hr hd.1 (le_of_not_ge hrd)))
        unfold bmSellUtil at *
        nlinarith only [h1,h2]
  · intro h r hr
    let m := D.max' ⟨r,hr⟩
    have hmax : m ∈ D := D.max'_mem _
    have htm : m ≤ t := le_of_not_ge fun hmt => h ⟨m,hmax,hmt⟩
    have hempty : {z : ℝ | z ∈ D ∧ m < z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => (not_le_of_gt hz.2) (D.le_max' _ hz.1)
    have hz : bmSellUtil D q m m = 0 := by
      simp [bmSellUtil,sellerEnvelopePay,sellerRent,D.finite_toSet,hempty]
    have h1 := hic m hmax r hr
    rw [hz] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr htm) (hn r hr)
    unfold bmSellUtil at *
    nlinarith only [h1,h2]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

theorem bm_interimXB_nonneg (A : Mechanism J) (i : B) (r : ℝ) : 0 ≤ A.interimXB i r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_interimXS_nonneg (A : Mechanism J) (j : S) (r : ℝ) : 0 ≤ A.interimXS j r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_ic_monoB (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (i : B) :
    MonotoneOn (A.interimXB i) (D (.inl i)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.1 i d hd r hr
  have b := hic.1 i r hr d hd
  unfold Mechanism.utilB at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_ic_antiS (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (j : S) :
    AntitoneOn (A.interimXS j) (D (.inr j)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.2 j d hd r hr
  have b := hic.2 j r hr d hd
  unfold Mechanism.utilS at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_intpayB (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : B)
    (r : ℝ) (hr : r ∈ D (.inl i)) :
    A.interimPayB i r = buyerEnvelopePay (D (.inl i)) (A.interimXB i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateBuyer θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨?_,varθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using varθ.1 k
  unfold Mechanism.interimPayB
  calc
    _ = ∫ _ : Profile B S, buyerEnvelopePay (D (.inl i)) (A.interimXB i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateBuyer] using (henv _ hθ).1 i
    _ = _ := by simp

theorem bm_buyer_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : B) (G : Finset ℝ) (he : D (.inl i) = (G : Set ℝ)) (t : ℝ) :
    ((∃ d ∈ G, d ≤ t) → 0 ≤ A.utilB i t (floorTo (G : Set ℝ) t) ∧
      ∀ r ∈ G, A.utilB i t r ≤ A.utilB i t (floorTo (G : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ G, d ≤ t) → ∀ r ∈ G, A.utilB i t r ≤ 0) := by
  classical
  have hn (z) (hz : z ∈ G) : z ∈ D (.inl i) := he ▸ hz
  have huv (v r) (hr : r ∈ G) : A.utilB i v r = bmBuyUtil G (A.interimXB i) v r := by
    simp only [Mechanism.utilB, bmBuyUtil, bm_intpayB hJ D hdom A henv i r (hn r hr), he]
  have g := bm_floor_menu G (A.interimXB i) (fun z _ => bm_interimXB_nonneg A i z)
    (he ▸ bm_ic_monoB A D hic i)
    (fun d hd r hr => by simpa only [← huv d r hr, ← huv d d hd] using hic.1 i d (hn d hd) r (hn r hr))
    (fun d hd => by simpa only [← huv d d hd] using hir.1 i d (hn d hd)) t
  constructor
  · intro h
    have hmem : floorTo (G : Set ℝ) t ∈ G := by
      let Q := G.filter (fun d => d ≤ t)
      have hQ : Q.Nonempty := by obtain ⟨d,hd,ht⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩⟩
      let m := Q.max' hQ
      have hm := Finset.mem_filter.mp (Q.max'_mem hQ)
      have hgate : floorTo (G : Set ℝ) t = m :=
        (show IsGreatest {d : ℝ | d ∈ G ∧ d ≤ t} m from
          ⟨hm,fun d hd => Q.le_max' d (Finset.mem_filter.mpr hd)⟩).csSup_eq
      exact hgate ▸ hm.1
    exact ⟨(huv _ _ hmem).symm ▸ (g.1 h).1,fun r hr => by simpa only [huv t r hr,huv t _ hmem] using (g.1 h).2 r hr⟩
  · intro h r hr
    simpa only [huv t r hr] using g.2 h r hr

theorem bm_intpayS (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : S)
    (r : ℝ) (hr : r ∈ D (.inr i)) :
    A.interimPayS i r = sellerEnvelopePay (D (.inr i)) (A.interimXS i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateSeller θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨varθ.1,?_⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using varθ.2 k
  unfold Mechanism.interimPayS
  calc
    _ = ∫ _ : Profile B S, sellerEnvelopePay (D (.inr i)) (A.interimXS i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateSeller] using (henv _ hθ).2 i
    _ = _ := by simp

theorem bm_seller_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : S) (G : Finset ℝ) (he : D (.inr i) = (G : Set ℝ)) (t : ℝ) :
    ((∃ d ∈ G, t ≤ d) → 0 ≤ A.utilS i t (ceilTo (G : Set ℝ) t) ∧
      ∀ r ∈ G, A.utilS i t r ≤ A.utilS i t (ceilTo (G : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ G, t ≤ d) → ∀ r ∈ G, A.utilS i t r ≤ 0) := by
  classical
  have hn (z) (hz : z ∈ G) : z ∈ D (.inr i) := he ▸ hz
  have huv (v r) (hr : r ∈ G) : A.utilS i v r = bmSellUtil G (A.interimXS i) v r := by
    simp only [Mechanism.utilS, bmSellUtil, bm_intpayS hJ D hdom A henv i r (hn r hr), he]
  have g := bm_ceil_menu G (A.interimXS i) (fun z _ => bm_interimXS_nonneg A i z)
    (he ▸ bm_ic_antiS A D hic i)
    (fun d hd r hr => by simpa only [← huv d r hr, ← huv d d hd] using hic.2 i d (hn d hd) r (hn r hr))
    (fun d hd => by simpa only [← huv d d hd] using hir.2 i d (hn d hd)) t
  constructor
  · intro h
    have hmem : ceilTo (G : Set ℝ) t ∈ G := by
      let Q := G.filter (fun d => t ≤ d)
      have hQ : Q.Nonempty := by obtain ⟨d,hd,ht⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩⟩
      let m := Q.min' hQ
      have hm := Finset.mem_filter.mp (Q.min'_mem hQ)
      have hgate : ceilTo (G : Set ℝ) t = m :=
        (show IsLeast {d : ℝ | d ∈ G ∧ t ≤ d} m from
          ⟨hm,fun d hd => Q.min'_le d (Finset.mem_filter.mpr hd)⟩).csInf_eq
      exact hgate ▸ hm.1
    exact ⟨(huv _ _ hmem).symm ▸ (g.1 h).1,fun r hr => by simpa only [huv t r hr,huv t _ hmem] using (g.1 h).2 r hr⟩
  · intro h r hr
    simpa only [huv t r hr] using g.2 h r hr

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

/-- On an interval, a seller below its lower endpoint uses the endpoint and one above its
upper endpoint opts out. On the interval the original incentive constraints apply. -/
theorem bm_interval_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D) (A : Mechanism J)
    (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (j : S) (l u : ℝ) (hlu : l < u) (he : D (.inr j) = Set.Icc l u) (t : ℝ) :
    (t ≤ u → 0 ≤ A.utilS j t (proj l u t) ∧
      ∀ r ∈ Set.Icc l u, A.utilS j t r ≤ A.utilS j t (proj l u t)) ∧
    (u < t → ∀ r ∈ Set.Icc l u, A.utilS j t r ≤ 0) := by
  have hl : l ∈ D (.inr j) := he ▸ left_mem_Icc.mpr hlu.le
  have hu : u ∈ D (.inr j) := he ▸ right_mem_Icc.mpr hlu.le
  constructor
  · intro htu
    by_cases hlt : l ≤ t
    · have ht : t ∈ D (.inr j) := he ▸ (show t ∈ Set.Icc l u from ⟨hlt,htu⟩)
      rw [show proj l u t = t by simp [proj,min_eq_right htu,max_eq_right hlt]]
      exact ⟨hir.2 j t ht,fun r hr => hic.2 j t ht r (he ▸ hr)⟩
    · have htl := le_of_not_ge hlt
      rw [show proj l u t = l by simp [proj,min_eq_right htu,max_eq_left htl]]
      constructor
      · have ha := hir.2 j l hl
        have hb := mul_nonneg (sub_nonneg.mpr htl) (bm_interimXS_nonneg A j l)
        unfold Mechanism.utilS at *
        nlinarith only [ha,hb]
      · intro r hr
        have ha := hic.2 j l hl r (he ▸ hr)
        have hb := mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr ((bm_ic_antiS A D hic j) hl (he ▸ hr) hr.1))
        unfold Mechanism.utilS at *
        nlinarith only [ha,hb]
  · intro hut r hr
    have hn : ¬ (Icc l u).Finite := (Set.Icc_infinite hlu).not_finite
    have hz : A.utilS j u u = 0 := by
      rw [Mechanism.utilS,bm_intpayS hJ D hdom A henv j u hu,he]
      simp [sellerEnvelopePay,sellerRent, hn, csSup_Icc hlu.le]
    have ha := hic.2 j u hu r (he ▸ hr)
    rw [hz] at ha
    have hb := mul_nonneg (sub_nonneg.mpr hut.le) (bm_interimXS_nonneg A j r)
    unfold Mechanism.utilS at *
    nlinarith only [ha,hb]
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {J : Market B S}

theorem bm_finite_buyer_rule (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D)
    (hir : A.IsIIROn D) (i : B) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : Finset ℝ) (hc : ∀ᵐ t ∂μ, ∃ g ∈ G, g ≤ t)
    (he : J.buyerLaw i = μ.map (floorTo (G : Set ℝ)))
    (hD : IsNaturalDomain (J.buyerLaw i) (D (.inl i))) :
    Nonempty (ReportRule μ (floorTo (G : Set ℝ)) (A.utilB i)) := by
  classical
  have hμ : IsFiniteSupport (J.buyerLaw i) := he ▸ bm_floor_finiteSupport G μ hc
  have hD' := bm_buyer_atoms_domain hμ hD
  obtain ⟨hfin,ha⟩ := bm_finite_atoms hμ
  let K := hfin.toFinset
  have hKD : (K : Set ℝ) = atoms (J.buyerLaw i) := hfin.coe_toFinset
  have hm : Measurable (floorTo (G : Set ℝ)) := bm_meas_floor G
  have hGK : ∀ᵐ t ∂μ, floorTo (G : Set ℝ) t ∈ K := by
    apply ae_of_ae_map hm.aemeasurable
    rwa [← he, show (fun t => t ∈ K) = (fun t => t ∈ atoms (J.buyerLaw i)) from by ext; exact Set.ext_iff.mp hKD _]
  have hs : (K : Set ℝ) ⊆ (G : Set ℝ) := by
    rw [hKD]
    apply bm_atoms_subset
    rw [he,Measure.map_apply hm G.finite_toSet.measurableSet.compl]
    exact mem_ae_iff.mp (hc.mono fun t ht => bm_floor_grid G t ht)
  let P := {t : ℝ | ∃ d ∈ K, d ≤ t}
  have hP : MeasurableSet P := by
    have heq : P = ⋃ d : K, Set.Ici (d : ℝ) := by
      ext t
      simp [P]
    rw [heq]
    exact MeasurableSet.iUnion (fun d : K => measurableSet_Ici (a := (d : ℝ)))
  have hKact : ∀ᵐ t ∂μ, t ∈ P := by
    filter_upwards [hc,hGK] with t h hg
    exact ⟨_,hg,bm_floor_le G t h⟩
  have hkeq : floorTo (K : Set ℝ) =ᵐ[μ] floorTo (G : Set ℝ) := by
    filter_upwards [hc,hGK] with t ht hk
    apply IsGreatest.csSup_eq
    exact ⟨⟨hk,bm_floor_le G t ht⟩, fun z hz => le_csSup ⟨t,fun _ h => h.2⟩ ⟨hs hz.1,hz.2⟩⟩
  exact ⟨makeRule _ P (K : Set ℝ) (bm_meas_floor K) hP hKact hkeq
    (bm_floor_grid K) (bm_buyer_response hJ D hdom A henv hic hir i K (hD'.trans hKD.symm))⟩

private theorem bm_ceil_grid (G : Finset ℝ) (t : ℝ) (ht : ∃ d ∈ G, t ≤ d) :
    ceilTo (G : Set ℝ) t ∈ G := by
  classical
  let K := G.filter (t ≤ ·)
  have hK : K.Nonempty := by simpa [K,Finset.Nonempty,and_assoc] using ht
  have hmin := K.min'_mem hK
  have heq : ceilTo (G : Set ℝ) t = K.min' hK := by
    apply IsLeast.csInf_eq
    exact ⟨Finset.mem_filter.mp hmin,fun _ hx => Finset.min'_le K _ (Finset.mem_filter.mpr hx)⟩
  rw [heq]
  exact (Finset.mem_filter.mp hmin).1

theorem bm_natural_seller_rule (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D)
    (hir : A.IsIIROn D) (j : S) (hD : IsNaturalDomain (J.sellerLaw j) (D (.inr j))) :
    Nonempty (ReportRule (J.sellerLaw j) id (A.utilS j)) := by
  classical
  rcases hD with ⟨hμ, he⟩ | ⟨l,u,f,hr,he⟩
  · obtain ⟨hfin,ha⟩ := bm_finite_atoms hμ
    let K := hfin.toFinset
    have heK : (K : Set ℝ) = atoms (J.sellerLaw j) := hfin.coe_toFinset
    have hak : ∀ᵐ t ∂J.sellerLaw j, t ∈ K := by simpa [K] using ha
    let Q := {t : ℝ | ∃ d ∈ K, t ≤ d}
    have hQ : MeasurableSet Q := by
      have heq : Q = ⋃ d : K, Set.Iic (d : ℝ) := by
        ext t
        simp [Q]
      rw [heq]
      exact MeasurableSet.iUnion (fun d : K => measurableSet_Iic (a := (d : ℝ)))
    have hkae : ceilTo (K : Set ℝ) =ᵐ[J.sellerLaw j] id := by
      filter_upwards [hak] with t ht
      exact IsLeast.csInf_eq ⟨⟨ht,le_rfl⟩,fun _ h => h.2⟩
    exact ⟨makeRule _ Q (K : Set ℝ) (bm_meas_ceil K) hQ
      (hak.mono fun t ht => ⟨t,ht,le_rfl⟩) hkae (bm_ceil_grid K)
      (bm_seller_response hJ D hdom A henv hic hir j K (he.trans heK.symm))⟩
  · have ha := bm_interval_ae hr
    have hm : Measurable (proj l u) := by unfold proj; fun_prop
    have heq : proj l u =ᵐ[J.sellerLaw j] id :=
      ha.mono fun t ht => by simp [proj, min_eq_right ht.2, max_eq_right ht.1]
    refine ⟨makeRule (proj l u) (Set.Iic u) (Set.Icc l u) hm measurableSet_Iic
      (ha.mono fun _ h => h.2) heq ?_ ?_⟩
    · intro t _
      exact ⟨le_max_left _ _,max_le hr.1.le (min_le_left _ _)⟩
    · intro t
      have hrule := bm_interval_response hJ D hdom A henv hic hir j l u hr.1 he t
      exact ⟨hrule.1,fun h => hrule.2 (lt_of_not_ge h)⟩

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Countable B] [Countable S] {I J : Market B S}

/-- Countable intersections of coordinatewise almost-sure facts hold for a random profile. -/
theorem bm_joint_ae (I : Market B S) (hI : I.IsValid) (P : B → ℝ → Prop) (Q : S → ℝ → Prop)
    (hp : ∀ i, ∀ᵐ t ∂I.buyerLaw i, P i t) (hq : ∀ j, ∀ᵐ t ∂I.sellerLaw j, Q j t) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, P i (θ.1 i)) ∧ ∀ j, Q j (θ.2 j) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  apply Filter.Eventually.and <;> rw [ae_all_iff]
  · intro i
    have h : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    exact h.quasiMeasurePreserving.tendsto_ae (hp i)
  · intro j
    have h : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    exact h.quasiMeasurePreserving.tendsto_ae (hq j)

theorem bmDomain_ae (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, ∀ᵐ t ∂J.law u, t ∈ D u) : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D :=
  bm_joint_ae J hJ (fun i t => t ∈ D (.inl i)) (fun j t => t ∈ D (.inr j))
    (fun i => hD (.inl i)) (fun j => hD (.inr j))

namespace ReportTranslation
variable (T : ReportTranslation B S)

theorem active_ae (hI : I.IsValid) (hP : ∀ i, ∀ᵐ t ∂I.buyerLaw i, t ∈ T.P i)
    (hQ : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ∈ T.Q j) : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active :=
  bm_joint_ae I hI (fun i t => t ∈ T.P i) (fun j t => t ∈ T.Q j) hP hQ

theorem dominance_ae (hI : I.IsValid) (hB : ∀ i, ∀ᵐ t ∂I.buyerLaw i, T.f i t ≤ t)
    (hS : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ≤ T.g j t) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, T.f i (θ.1 i) ≤ θ.1 i) ∧ ∀ j, θ.2 j ≤ T.g j (θ.2 j) :=
  bm_joint_ae I hI (fun i t => T.f i t ≤ t) (fun j t => t ≤ T.g j t) hB hS

omit [Countable B] [Countable S] in
theorem profile_preserving_laws (hI : I.IsValid)
    (hb : ∀ i, (I.buyerLaw i).map (T.f i) = J.buyerLaw i)
    (hs : ∀ j, (I.sellerLaw j).map (T.g j) = J.sellerLaw j) :
    MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J) := by
  have h := bm_map_preserving I hI T.f T.g T.mf T.mg
  have hh : typeMeasure (bmMapped I T.f T.g) = typeMeasure J := by
    unfold typeMeasure bmMapped
    rw [funext hb,funext hs]
  exact hh ▸ h

omit [Countable B] [Countable S] in
theorem profile_preserving_floor (hI : I.IsValid) (G : B → Finset ℝ)
    (hb : ∀ i, T.f i =ᵐ[I.buyerLaw i] floorTo (G i : Set ℝ))
    (hs : ∀ j, T.g j =ᵐ[I.sellerLaw j] id) :
    MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I)
      (typeMeasure (I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw))) := by
  apply T.profile_preserving_laws hI
  · intro i; exact Measure.map_congr (hb i)
  · intro j
    change _ = I.sellerLaw j
    rw [Measure.map_congr (hs j),Measure.map_id]

end ReportTranslation
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch.ReportTranslation
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

private theorem edgeMeas (A : Mechanism I) (e : B × S) :
    Measurable (fun θ : Profile B S => (θ.1 e.1 - θ.2 e.2) * A.x e θ) :=
  (((measurable_pi_apply e.1).comp measurable_fst).sub
    ((measurable_pi_apply e.2).comp measurable_snd)).mul
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

private theorem gftIntegrable (A : Mechanism I)
    (h : (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ| ∂typeMeasure I) < ⊤) :
    Integrable A.gftIntegrand (typeMeasure I) := by
  classical
  unfold Mechanism.gftIntegrand
  simp_rw [tsum_fintype]
  apply integrable_finsetSum
  intro e _
  refine ⟨(edgeMeas A e).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using lt_of_le_of_lt (lintegral_mono
    (fun θ => ENNReal.le_tsum (f := fun e : I.edges => ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ|) e)) h

private theorem boundedGains (A : Mechanism I) (hI : I.IsValid)
    (hbnd : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0) :
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ| ∂typeMeasure I) < ⊤ := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  simp_rw [tsum_fintype]
  rw [lintegral_finsetSum]
  · apply ENNReal.sum_lt_top.mpr
    intro e _
    let i := e.val.1
    let j := e.val.2
    obtain ⟨K, hK⟩ := hbnd (.inl i)
    obtain ⟨L, hL⟩ := hbnd (.inr j)
    have hb : ∀ᵐ t ∂I.buyerLaw i, t ∈ Set.Icc (-K) K := mem_ae_iff.mpr hK
    have hs : ∀ᵐ t ∂I.sellerLaw j, t ∈ Set.Icc (-L) L := mem_ae_iff.mpr hL
    have mb : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have ms : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    apply lt_of_le_of_lt (b := ∫⁻ _ : Profile B S, ENNReal.ofReal (K+L) ∂typeMeasure I)
    · apply lintegral_mono_ae
      filter_upwards [mb.quasiMeasurePreserving.tendsto_ae hb, ms.quasiMeasurePreserving.tendsto_ae hs] with θ hb hs
      have hx : A.x e θ ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul, abs_of_nonneg (show 0 ≤ A.x e θ from ENNReal.toReal_nonneg)]
      apply (mul_le_of_le_one_right (abs_nonneg _) hx).trans
      apply abs_le.mpr
      have hb' : -K ≤ θ.1 i ∧ θ.1 i ≤ K := hb
      have hs' : -L ≤ θ.2 j ∧ θ.2 j ≤ L := hs
      change -(K+L) ≤ θ.1 i - θ.2 j ∧ θ.1 i - θ.2 j ≤ K+L
      exact ⟨by linarith [hb'.1,hs'.2], by linarith [hb'.2, hs'.1]⟩
    · simp
  · intro e _; exact (edgeMeas A e).abs.ennreal_ofReal

theorem accounting (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (hedge : J.edges = I.edges) (A : Mechanism J) (hA : A.Admissible)
    (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active)
    (hbnd : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0)
    (hdom : ∀ᵐ θ ∂typeMeasure I, (∀ i, T.f i (θ.1 i) ≤ θ.1 i) ∧ ∀ j, θ.2 j ≤ T.g j (θ.2 j)) :
    let A' := T.lift I J hI hF A
    (∫⁻ θ, ∑' u : B ⊕ S, ENNReal.ofReal |A'.pay θ u| ∂typeMeasure I) < ⊤ ∧
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A'.x e θ| ∂typeMeasure I) < ⊤ ∧
    A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by
  classical
  let A' := T.lift I J hI hF A
  let φ := bmMapProfile T.f T.g
  have hgain := boundedGains A' hI hbnd
  refine ⟨?_, hgain, ?_, ?_⟩
  · let p (θ : Profile B S) := ∑' u, ENNReal.ofReal |A.pay θ u|
    have m : Measurable p := Measurable.tsum (fun u => (A.pay_meas u).abs.ennreal_ofReal)
    calc
      _ = ∫⁻ θ, p (φ θ) ∂typeMeasure I := by
        apply lintegral_congr_ae
        filter_upwards [hact] with θ ht
        simp only [lift,if_pos ht,p,φ]
      _ = _ := hp.lintegral_comp m
      _ < ⊤ := hA.1
  · have hj := gftIntegrable A hA.2.1
    have hi := gftIntegrable A' hgain
    have hm : Measurable A.gftIntegrand := Measurable.tsum (fun e => edgeMeas A e)
    change (∫ θ, A.gftIntegrand θ ∂typeMeasure J) ≤ ∫ θ, A'.gftIntegrand θ ∂typeMeasure I
    calc
      _ = ∫ θ, A.gftIntegrand (φ θ) ∂typeMeasure I := by
        rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
      _ ≤ _ := by
        apply integral_mono_ae ((hp.integrable_comp hj.aestronglyMeasurable).mpr hj) hi
        filter_upwards [hact,hdom] with θ ht hd
        unfold Mechanism.gftIntegrand
        rw [hedge]
        simp only [tsum_fintype]
        apply Finset.sum_le_sum
        intro e _
        rw [show A'.x e θ = _ from T.x_eq hI hF A θ e,if_pos ht]
        exact mul_le_mul_of_nonneg_right (sub_le_sub (hd.1 _) (hd.2 _)) ENNReal.toReal_nonneg
  · let p (θ : Profile B S) := ∑' u, A.pay θ u
    have m : Measurable p := Measurable.tsum A.pay_meas
    unfold Mechanism.Rev
    calc
      _ = ∫ θ, p (φ θ) ∂typeMeasure I := by
        apply integral_congr_ae
        filter_upwards [hact] with θ ht
        simp only [lift,if_pos ht,p,φ]
      _ = ∫ θ, p θ ∂typeMeasure J := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable m.aestronglyMeasurable]

end BilatMatch.ReportTranslation
end

section
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

theorem bm_meas_x {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

theorem bm_meas_xB [Countable S] {I : Market B S} (A : Mechanism I) (i : B) : Measurable (A.xB i) :=
  Measurable.tsum (fun j => bm_meas_x A (i,j))

theorem bm_meas_xS [Countable B] {I : Market B S} (A : Mechanism I) (j : S) : Measurable (A.xS j) :=
  Measurable.tsum (fun i => bm_meas_x A (i,j))

theorem bm_meas_updateB (i : B) (r : ℝ) : Measurable (fun θ : Profile B S => updateBuyer θ i r) := by
  classical
  unfold updateBuyer
  fun_prop

theorem bm_meas_updateS (j : S) (r : ℝ) : Measurable (fun θ : Profile B S => updateSeller θ j r) := by
  classical
  unfold updateSeller
  fun_prop

end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch.ReportTranslation
variable {B S : Type*} [Fintype B] [Fintype S] (T : ReportTranslation B S)
variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)
  (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
  (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active)

private theorem integral_map_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {v : Measure X} {w : Measure Y} {m : X → Y} (hm : MeasurePreserving m v w)
    {f : X → ℝ} {g : Y → ℝ} (hg : Measurable g) (hfg : ∀ᵐ x ∂v, f x = g (m x)) :
    ∫ x, f x ∂v = ∫ y, g y ∂w := by
  rw [integral_congr_ae hfg, ← hm.map_eq, integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]


include hp hact

open Classical in
theorem interimB (i : B) (r : ℝ) :
    (T.lift I J hI hF A).interimXB i r = (if r ∈ T.P i then A.interimXB i (T.f i r) else 0) ∧
    (T.lift I J hI hF A).interimPayB i r = (if r ∈ T.P i then A.interimPayB i (T.f i r) else 0) := by
  by_cases hr : r ∈ T.P i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXB
      apply integral_map_ae hp ((bm_meas_xB A i).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.xB_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
    · unfold Mechanism.interimPayB
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xB_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))

open Classical in
theorem utilB_eq (i : B) (t r : ℝ) :
    (T.lift I J hI hF A).utilB i t r = if r ∈ T.P i then A.utilB i t (T.f i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimB hI hF A hp hact i r
  by_cases h : r ∈ T.P i <;> simp [Mechanism.utilB, hx, hp', h]

theorem integrableB (hA : A.Admissible) (i : B) (r : ℝ) :
    Integrable (fun θ => (T.lift I J hI hF A).pay (updateBuyer θ i r) (.inl i)) (typeMeasure I) := by
  classical
  by_cases hr : r ∈ T.P i
  · have hint := hA.2.2.1 i (T.f i r)
    apply ((hp.integrable_comp hint.aestronglyMeasurable).mpr hint).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
    rfl
  · apply (integrable_zero (Profile B S) ℝ (typeMeasure I)).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_neg (fun hu => hr ((T.updateB_active hθ i r).mp hu))]
    rfl

open Classical in
theorem interimS (i : S) (r : ℝ) :
    (T.lift I J hI hF A).interimXS i r = (if r ∈ T.Q i then A.interimXS i (T.g i r) else 0) ∧
    (T.lift I J hI hF A).interimPayS i r = (if r ∈ T.Q i then A.interimPayS i (T.g i r) else 0) := by
  by_cases hr : r ∈ T.Q i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXS
      apply integral_map_ae hp ((bm_meas_xS A i).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.xS_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
    · unfold Mechanism.interimPayS
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xS_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))

open Classical in
theorem utilS_eq (i : S) (t r : ℝ) :
    (T.lift I J hI hF A).utilS i t r = if r ∈ T.Q i then A.utilS i t (T.g i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimS hI hF A hp hact i r
  by_cases h : r ∈ T.Q i <;> simp [Mechanism.utilS, hx, hp', h]

theorem integrableS (hA : A.Admissible) (i : S) (r : ℝ) :
    Integrable (fun θ => (T.lift I J hI hF A).pay (updateSeller θ i r) (.inr i)) (typeMeasure I) := by
  classical
  by_cases hr : r ∈ T.Q i
  · have hint := hA.2.2.2 i (T.g i r)
    apply ((hp.integrable_comp hint.aestronglyMeasurable).mpr hint).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
    rfl
  · apply (integrable_zero (Profile B S) ℝ (typeMeasure I)).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_neg (fun hu => hr ((T.updateS_active hθ i r).mp hu))]
    rfl

end BilatMatch.ReportTranslation
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm_lift_rules (I : Market B S) (hI : I.IsValid)
    (hbound : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0)
    (G : B → Finset ℝ) (hcover : ∀ i, ∀ᵐ t ∂I.buyerLaw i, ∃ g ∈ G i, g ≤ t)
    (A : Mechanism (I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)))
    (hA : A.Admissible)
    (BR : ∀ i, ReportRule (I.buyerLaw i) (floorTo (G i : Set ℝ)) (A.utilB i))
    (SR : ∀ j, ReportRule (I.sellerLaw j) id (A.utilS j)) :
    ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
      A'.IsIIROn (wholeLine B S) ∧ A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by
  classical
  let J := I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)
  have hF : J.family = I.family := rfl
  have hE : J.edges = I.edges := rfl
  let T : ReportTranslation B S := {
    f := fun i => (BR i).map, g := fun j => (SR j).map,
    mf := fun i => (BR i).map_meas,mg := fun j => (SR j).map_meas,
    P := fun i => (BR i).active,Q := fun j => (SR j).active,
    mP := fun i => (BR i).active_meas,mQ := fun j => (SR j).active_meas }
  have hp := T.profile_preserving_floor hI G (fun i => (BR i).ae_map) (fun j => (SR j).ae_map)
  have ha := T.active_ae hI (fun i => (BR i).ae_active) (fun j => (SR j).ae_active)
  have hd := T.dominance_ae hI (fun i => ((BR i).ae_map.and (hcover i)).mono (fun t ht =>
    ht.1.trans_le (bm_floor_le (G i) t ht.2))) (fun j => (SR j).ae_map.mono (fun _ h => h.symm.le))
  obtain ⟨hpay,hgain,hge,hr⟩ := T.accounting hI hF hE A hA hp ha hbound hd
  refine ⟨T.lift _ _ hI hF A, ⟨hpay,hgain,T.integrableB hI hF A hp ha hA,T.integrableS hI hF A hp ha hA⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,hge,hr⟩
  · intro i t _ r _
    rw [T.utilB_eq hI hF A hp ha, T.utilB_eq hI hF A hp ha]
    exact (BR i).ic t r
  · intro j t _ r _
    rw [T.utilS_eq hI hF A hp ha, T.utilS_eq hI hF A hp ha]
    exact (SR j).ic t r
  · intro i t _
    rw [T.utilB_eq hI hF A hp ha]
    exact (BR i).ir t
  · intro j t _
    rw [T.utilS_eq hI hF A hp ha]
    exact (SR j).ir t
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm38_cap_mem {α : ℝ} {𝔖 : Set (Measure ℝ)} (h𝔖 : IsSellerClass α 𝔖)
    {G : Measure ℝ} (hG : G ∈ 𝔖) {D κ : Set ℝ}
    (hD : ∀ᵐ c ∂regularize α G, c ∈ D) (hκ : IsCap D κ) (hp : 0 < regularize α G κ) :
    ProbabilityTheory.cond (regularize α G) κ ∈ 𝔖 := by
  let L := {x : ℝ | ∃ y ∈ κ, x ≤ y}
  have hlow : IsLowerSet L := by
    rintro x y hy ⟨z,hz,h⟩
    exact ⟨z,hz,hy.trans h⟩
  have heq : κ =ᵐ[regularize α G] L := by
    filter_upwards [hD] with t ht
    change (t ∈ κ) = (t ∈ L)
    apply propext
    exact ⟨fun h => ⟨t,h,le_rfl⟩,fun ⟨z,hz,hle⟩ => hκ.2 z hz t ht hle⟩
  have hm := measure_congr heq
  have hc : ProbabilityTheory.cond (regularize α G) κ = ProbabilityTheory.cond (regularize α G) L := by
    simp only [ProbabilityTheory.cond,hm,Measure.restrict_congr_set heq]
  rw [hc]
  exact (h𝔖 G hG).2.2 L hlow (hm ▸ hp)

theorem bm38_weights {n : ℕ} (v w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) :
    IsFiniteSupport (finiteLaw v w) ∧ atoms (finiteLaw v w) = Set.range v := by
  classical
  let X := Finset.univ.image v
  have hr : (X : Set ℝ) = Set.range v := by simp [X]
  have hmass : (finiteLaw v w) (X : Set ℝ)ᶜ = 0 := by
    rw [finiteLaw, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [Measure.smul_apply,X]
  have hprob : IsProbabilityMeasure (finiteLaw v w) := by
    constructor
    simp only [finiteLaw,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),hs,ENNReal.ofReal_one]
  refine ⟨⟨hprob,X,hmass⟩,Set.Subset.antisymm (hr ▸ bm_atoms_subset hmass) ?_⟩
  rintro _ ⟨i,rfl⟩
  unfold atoms
  change 0 < finiteLaw v w {v i}
  rw [finiteLaw,Measure.finsetSum_apply]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i))
  simpa [Measure.smul_apply] using ENNReal.ofReal_pos.mpr (hw i)

theorem bm38_natural_aux {μ : Measure ℝ} {D : Set ℝ} (hD : IsNaturalDomain μ D) :
    IsAuxDomain μ D := by
  rcases hD with ⟨hf,rfl⟩ | ⟨l,u,f,hr,rfl⟩
  · letI := hf.1
    have h := bm_finite_atoms hf
    exact ⟨Or.inl ⟨h.1,h.2.exists⟩, mem_ae_iff.mp h.2⟩
  · exact ⟨Or.inr ⟨l,u,hr.1.le,rfl⟩,mem_ae_iff.mp (bm_interval_ae hr)⟩

end BilatMatch
namespace BilatMatch
open MeasureTheory
theorem bm38_interval_weak {α l u : ℝ} {F : Measure ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw F l u f)
    (hmono : MonotoneOn (intervalAlphaCost α F l f) (Set.Ico l u)) :
    IsAlphaWeaklyRegular α F (Set.Icc l u) (intervalAlphaCost α F l f) := by
  refine ⟨Or.inr ⟨l,u,f,hr,rfl,rfl⟩, hmono.mono ?_⟩
  intro t ht
  refine ⟨ht.1.1,lt_of_le_of_ne ht.1.2 ?_⟩
  rintro rfl
  have hm : F (Set.Ici t) = 0 := by
    rw [hr.2.2.2.2,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici]
    have hn : l ∉ Set.Ici t := not_le.mpr hr.1
    have hnull : (volume.restrict (Set.Ioo l t)) (Set.Ici t) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ici]
      have he : Set.Ici t ∩ Set.Ioo l t = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => (not_lt_of_ge h.1) h.2.2)
      rw [he,measure_empty]
    simp only [Set.indicator_of_notMem hn, smul_zero, zero_add]
    exact (withDensity_absolutelyContinuous _ _) hnull
  exact ht.2.ne' hm

theorem bm38_seller_domain {α : ℝ} {F : Measure ℝ}
    (hs : IsFiniteSupport F ∨ IsRegularIntervalSeller α F)
    (hr : IsFiniteSupport F → IsAlphaWeaklyRegular α (reconLaw α F) (atoms (reconLaw α F))
        (alphaVirtualCost α (reconLaw α F))) :
    ∃ D τ, IsNaturalDomain (regularize α F) D ∧ IsAlphaWeaklyRegular α (regularize α F) D τ := by
  classical
  by_cases hf : IsFiniteSupport F
  · rw [regularize,if_pos hf]
    have h := hr hf
    refine ⟨_,_,?_,h⟩
    rcases h.1 with ⟨hf',_,_⟩ | ⟨l,u,f,hf',hd,_⟩
    · exact Or.inl ⟨hf',rfl⟩
    · exact Or.inr ⟨l,u,f,hf',hd⟩
  · rw [regularize,if_neg hf]
    obtain ⟨l,u,f,hl,hmon⟩ := hs.resolve_left hf
    exact ⟨_,_,Or.inr ⟨l,u,f,hl,rfl⟩,bm38_interval_weak hl hmon⟩
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
theorem bm38_bounded {μ : Measure ℝ} {D : Set ℝ} (hD : IsAuxDomain μ D) :
    ∃ k : ℝ, μ (Set.Icc (-k) k)ᶜ = 0 := by
  obtain ⟨hs,hd⟩ := hD
  have hb : BddBelow D ∧ BddAbove D := by
    rcases hs with ⟨hf,_⟩ | ⟨l,u,_,rfl⟩
    · exact ⟨hf.bddBelow,hf.bddAbove⟩
    · exact ⟨bddBelow_Icc,bddAbove_Icc⟩
  obtain ⟨⟨l,hl⟩,⟨u,hu⟩⟩ := hb
  refine ⟨max (-l) u,measure_mono_null (Set.compl_subset_compl.mpr ?_) hd⟩
  intro x hx
  exact ⟨(neg_le_iff_add_nonneg.mpr (by linarith [le_max_left (-l) u,hl hx])),(hu hx).trans (le_max_right _ _)⟩

theorem bm38_fb_finite {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    {D : B ⊕ S → Set ℝ} (hD : ∀ z, IsAuxDomain (I.law z) (D z)) : FB I < ⊤ := by
  classical
  choose k hk using fun u => bm38_bounded (hD u)
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  let c (e : B × S) := ENNReal.ofReal (k (.inl e.1) + k (.inr e.2))
  have h := bm_joint_ae I hI (fun i t => t ∈ Set.Icc (-k (.inl i)) (k (.inl i)))
    (fun j t => t ∈ Set.Icc (-k (.inr j)) (k (.inr j)))
    (fun i => mem_ae_iff.mpr (hk (.inl i))) (fun j => mem_ae_iff.mpr (hk (.inr j)))
  unfold FB
  apply lt_of_le_of_lt (b := ∫⁻ _θ : Profile B S, ∑' e, c e ∂typeMeasure I)
  · apply lintegral_mono_ae
    filter_upwards [h] with θ ⟨hb,hs⟩
    refine iSup₂_le fun M hM => ?_
    apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (f := ((↑) : M → B × S)) Subtype.val_injective c)
    apply ENNReal.tsum_le_tsum
    intro e
    apply ENNReal.ofReal_le_ofReal
    linarith [(hb e.val.1).2,(hs e.val.2).1]
  · simp [tsum_fintype,ENNReal.sum_lt_top,c]

end BilatMatch
end

section
open MeasureTheory BilatMatch
namespace BilatMatch

theorem bm38_buyer_extension {B S : Type*} [Fintype B] [Fintype S] (I : Market B S)
    (hI : I.IsValid) (hbound : ∀ u, ∃ K : ℝ, I.law u (Set.Icc (-K) K)ᶜ = 0)
    (G : B → Finset ℝ) (hcover : ∀ i, ∀ᵐ t ∂I.buyerLaw i, ∃ g ∈ G i, g ≤ t)
    (D : B ⊕ S → Set ℝ) :
    let J := I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)
    ∀ (hD : ∀ u, IsNaturalDomain (J.law u) (D u))
    (A : Mechanism J) (hadm : A.Admissible) (hbic : A.IsBICOn D) (hiir : A.IsIIROn D)
    (henv : A.IsNormalizedEnvelope D),
    ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
      A'.IsIIROn (wholeLine B S) ∧ A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by
  classical
  intro J hD A hadm hbic hiir henv
  letI : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  have hJB (i : B) : IsFiniteSupport (J.buyerLaw i) := bm_floor_finiteSupport _ _ (hcover i)
  have hJ : J.IsValid :=
    ⟨hI.family_matching, hI.family_nonempty, hI.family_downward, fun i => (hJB i).1,hI.sellerLaw_prob⟩
  have hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D := by
    apply bmDomain_ae J hJ D
    intro u
    rcases hD u with ⟨hm,hd⟩ | ⟨l,u,f,hr,hd⟩
    · rw [hd]
      exact (bm_finite_atoms hm).2
    · rw [hd]
      exact bm_interval_ae hr
  apply bm_lift_rules I hI hbound G hcover A hadm
  · intro i
    exact Classical.choice (bm_finite_buyer_rule hJ D hdom A henv hbic hiir i
      (I.buyerLaw i) (G i) (hcover i) rfl (hD (.inl i)))
  · intro j
    exact Classical.choice (bm_natural_seller_rule hJ D hdom A henv hbic hiir j (hD (.inr j)))

theorem bm38_extend_normalized {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    {D : B ⊕ S → Set ℝ} (hD : ∀ z, IsNaturalDomain (I.law z) (D z))
    (hb : ∀ i, IsFiniteSupport (I.buyerLaw i)) (α : ℝ) (A : Mechanism I)
    (ha : A.Admissible) (hc : A.IsBICOn D) (hr : A.IsIIROn D) (he : A.IsNormalizedEnvelope D)
    :
    ((A.GFT + α * A.Rev : ℝ) : EReal) ≤ Valpha I α := by
  classical
  let G := fun i => (bm_finite_atoms (hb i)).1.toFinset
  have hat i : ∀ᵐ t ∂I.buyerLaw i, t ∈ G i := by simpa [G] using (bm_finite_atoms (hb i)).2
  have hf i : (I.buyerLaw i).map (floorTo (G i : Set ℝ)) = I.buyerLaw i := by
    rw [← Measure.map_id (μ := I.buyerLaw i)]
    conv_lhs => rw [Measure.map_id]
    apply Measure.map_congr
    filter_upwards [hat i] with t ht
    change sSup {d : ℝ | d ∈ G i ∧ d ≤ t} = t
    apply le_antisymm
    · apply csSup_le
      · exact ⟨t,ht,le_rfl⟩
      · exact fun _ h => h.2
    · apply le_csSup
      · exact ⟨t,fun _ h => h.2⟩
      · exact ⟨ht,le_rfl⟩
  have hj : I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw) = I := by
    have hh : (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) = I.buyerLaw := funext hf
    rw [hh]; rfl
  have hh := bm38_buyer_extension I hI (fun z => bm38_bounded (bm38_natural_aux (hD z))) G
    (fun i => (hat i).mono fun t ht => ⟨t,ht,le_rfl⟩) D
  dsimp only at hh
  rw [hj] at hh
  obtain ⟨N,hn,hc',hr',hg,hrev⟩ := hh hD A ha hc hr he
  apply le_iSup₂_of_le N ⟨hn,hc',hr'⟩
  exact EReal.coe_le_coe_iff.mpr (by rw [hrev]; linarith)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm6_buyer_rent_le (D : Set ℝ) (hD : D.Finite) (q u : ℝ → ℝ)
    (hu : ∀ v ∈ D, 0 ≤ u v)
    (hic : ∀ v ∈ D, ∀ w ∈ D, w ≤ v → u w + (v-w)*q w ≤ u v) (v : ℝ) (hv : v ∈ D) :
    buyerRent D q v ≤ u v := by
  classical
  let P (v : ℝ) := hD.toFinset.filter (· < v)
  have hp (v d : ℝ) : d ∈ P v ↔ d ∈ D ∧ d < v := by simp [P]
  have hrep (v : ℝ) : buyerRent D q v = ∑ r ∈ P v, (succIn D r-r)*q r := by
    unfold buyerRent
    rw [if_pos hD]
    have he : {r | r ∈ D ∧ r < v} = (P v : Set ℝ) := by ext r; exact (hp v r).symm
    rw [he, finsum_mem_eq_finite_toFinset_sum _ (P v).finite_toSet]
    rw [Finset.finite_toSet_toFinset]
  rw [hrep]
  suffices h : ∀ n v, (P v).card = n → v ∈ D → ∑ r ∈ P v, (succIn D r-r)*q r ≤ u v from
    h _ _ rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hcard hv
    by_cases hn : (P v).Nonempty
    · let d := (P v).max' hn
      have hdmem : d ∈ P v := Finset.max'_mem _ _
      have hd := (hp v d).mp hdmem
      have hle (r) (hr : r ∈ D ∧ r < v) : r ≤ d := Finset.le_max' _ _ ((hp v r).mpr hr)
      have hs : succIn D d = v := by
        unfold succIn
        apply IsLeast.csInf_eq
        refine ⟨⟨hv,hd.2⟩,?_⟩
        intro r hr
        by_contra! h
        exact (not_lt_of_ge (hle r ⟨hr.1,h⟩)) hr.2
      have hnot : d ∉ P d := by simp [hp]
      have hdecomp : P v = insert d (P d) := by
        ext r
        simp only [Finset.mem_insert,hp]
        constructor
        · intro hr
          rcases (hle r hr).lt_or_eq with h|h
          · exact .inr ⟨hr.1,h⟩
          · exact .inl h
        · rintro (rfl|hr)
          · exact hd
          · exact ⟨hr.1, hr.2.trans hd.2⟩
      have hlt : (P d).card < n := by rw [← hcard,hdecomp,Finset.card_insert_of_notMem hnot]; omega
      have hpre := ih _ hlt d rfl hd.1
      rw [hdecomp,Finset.sum_insert hnot,hs]
      linarith [hic v hv d hd.1 hd.2.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hu v hv

theorem bm6_seller_rent_le (D : Set ℝ) (hD : D.Finite) (q u : ℝ → ℝ)
    (hu : ∀ v ∈ D, 0 ≤ u v)
    (hic : ∀ v ∈ D, ∀ w ∈ D, v ≤ w → u w + (w-v)*q w ≤ u v) (v : ℝ) (hv : v ∈ D) :
    sellerRent D q v ≤ u v := by
  classical
  let P (v : ℝ) := hD.toFinset.filter (v < ·)
  have hp (v d : ℝ) : d ∈ P v ↔ d ∈ D ∧ v < d := by simp [P]
  have hrep (v : ℝ) : sellerRent D q v = ∑ r ∈ P v, (r-predIn D r)*q r := by
    unfold sellerRent
    rw [if_pos hD]
    have he : {r | r ∈ D ∧ v < r} = (P v : Set ℝ) := by ext r; exact (hp v r).symm
    rw [he, finsum_mem_eq_finite_toFinset_sum _ (P v).finite_toSet]
    rw [Finset.finite_toSet_toFinset]
  rw [hrep]
  suffices h : ∀ n v, (P v).card = n → v ∈ D → ∑ r ∈ P v, (r-predIn D r)*q r ≤ u v from
    h _ _ rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hcard hv
    by_cases hn : (P v).Nonempty
    · let d := (P v).min' hn
      have hdmem : d ∈ P v := Finset.min'_mem _ _
      have hd := (hp v d).mp hdmem
      have hle (r) (hr : r ∈ D ∧ v < r) : d ≤ r := Finset.min'_le _ _ ((hp v r).mpr hr)
      have hs : predIn D d = v := by
        unfold predIn
        apply IsGreatest.csSup_eq
        refine ⟨⟨hv,hd.2⟩,?_⟩
        intro r hr
        by_contra! h
        exact (not_lt_of_ge (hle r ⟨hr.1,h⟩)) hr.2
      have hnot : d ∉ P d := by simp [hp]
      have hdecomp : P v = insert d (P d) := by
        ext r
        simp only [Finset.mem_insert,hp]
        constructor
        · intro hr
          rcases (hle r hr).lt_or_eq with h|h
          · exact .inr ⟨hr.1,h⟩
          · exact .inl h.symm
        · rintro (rfl|hr)
          · exact hd
          · exact ⟨hr.1, hd.2.trans hr.2⟩
      have hlt : (P d).card < n := by rw [← hcard,hdecomp,Finset.card_insert_of_notMem hnot]; omega
      have hpre := ih _ hlt d rfl hd.1
      rw [hdecomp,Finset.sum_insert hnot,hs]
      linarith [hic v hv d hd.1 hd.2.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hu v hv

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm6_dom_finite (D : B ⊕ S → Set ℝ) (hD : ∀ u, (D u).Finite) :
    (domainProfiles D).Finite := by
  have hs : ∀ u, Finite (D u) := fun u => (hD u).to_subtype
  letI (u : B ⊕ S) : Finite (D u) := hs u
  change Finite _
  apply Finite.of_injective (fun θ : domainProfiles D =>
    ((fun i : B => (⟨θ.val.1 i, θ.property.1 i⟩ : D (.inl i))),
     (fun j : S => (⟨θ.val.2 j, θ.property.2 j⟩ : D (.inr j)))))
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrArg (fun z => (z.1 i).val) h
  · funext j
    exact congrArg (fun z => (z.2 j).val) h

open Classical in
noncomputable def bm6_charge (D : Set ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ D then p x else 0

theorem bm6_meas_charge (D : Set ℝ) (hD : D.Finite) (p : ℝ → ℝ) : Measurable (bm6_charge D p) := by
  apply measurable_of_measurable_on_compl_finite D hD
  have h : Dᶜ.domRestrict (bm6_charge D p) = fun _ => 0 := by
    funext x
    exact if_neg x.property
  rw [h]
  exact measurable_const

theorem bm6_lintegral_finite {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (hE : E.Finite) (he : ∀ᵐ x ∂μ, x ∈ E) (f : X → ENNReal) (hfin : ∀ x ∈ E, f x < ⊤) :
    (∫⁻ x, f x ∂μ) < ⊤ := by
  classical
  let c := ∑ x ∈ hE.toFinset, f x
  have hc : c < ⊤ := ENNReal.sum_lt_top.mpr fun x hx => hfin x (hE.mem_toFinset.mp hx)
  have hbound : ∀ᵐ x ∂μ, f x ≤ c := he.mono fun x hx => Finset.single_le_sum
    (fun y _ => (zero_le : 0 ≤ f y)) (hE.mem_toFinset.mpr hx)
  exact (lintegral_mono_ae hbound).trans_lt (by simpa [lintegral_const] using ENNReal.mul_lt_top hc (measure_lt_top μ Set.univ))

theorem bm6_int_finite {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (hE : E.Finite) (he : ∀ᵐ x ∂μ, x ∈ E) {f : X → ℝ} (hf : Measurable f) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr
    (bm6_lintegral_finite hE he (fun x => ‖f x‖ₑ) (fun _ _ => enorm_lt_top))⟩

theorem bm6_int_any {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} (hE : E.Finite) (he : ∀ᵐ x ∂μ, x ∈ E)
    (f : X → ℝ) : Integrable f μ := by
  classical
  let g := E.indicator f
  have hg : Measurable g := by
    apply measurable_of_measurable_on_compl_finite E hE
    have h : Eᶜ.domRestrict g = fun _ => 0 := by
      funext x
      exact Set.indicator_of_notMem x.property _
    rw [h]
    exact measurable_const
  exact (bm6_int_finite hE he hg).congr (he.mono fun x hx => Set.indicator_of_mem hx _)

theorem bm6_admissible (J : Market B S) (hJ : J.IsValid)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, (D u).Finite) (he : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) : A.Admissible := by
  classical
  letI : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  letI : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  letI : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hE := bm6_dom_finite D hD
  refine ⟨bm6_lintegral_finite hE he _ ?_, bm6_lintegral_finite hE he _ ?_, ?_, ?_⟩
  · intro θ _; rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  · intro θ _; rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  · intro i r
    apply bm6_int_finite hE he
    apply (A.pay_meas _).comp
    unfold updateBuyer
    fun_prop
  · intro j r
    apply bm6_int_finite hE he
    apply (A.pay_meas _).comp
    unfold updateSeller
    fun_prop

theorem bm6_bic_mono {J : Market B S} (A : Mechanism J) {D : B ⊕ S → Set ℝ} (hb : A.IsBICOn D) :
    (∀ i, MonotoneOn (A.interimXB i) (D (.inl i))) ∧
    (∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) := by
  constructor
  · intro i x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|ht
    · rfl
    have h1 := hb.1 i x hx y hy
    have h2 := hb.1 i y hy x hx
    unfold Mechanism.utilB at h1 h2
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]
  · intro j x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|ht
    · rfl
    have h1 := hb.2 j x hx y hy
    have h2 := hb.2 j y hy x hx
    unfold Mechanism.utilS at h1 h2
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]

end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch

private theorem bm_shuffle {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (X × Y) × (X × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have stage₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have mid := ((measurePreserving_prodAssoc μ ν ν).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))).comp
      (measurePreserving_prodAssoc ν μ ν).symm
  exact ((measurePreserving_prodAssoc μ μ (ν.prod ν)).symm.comp
    ((MeasurePreserving.id μ).prod mid)).comp stage₁

open Classical in
private theorem bm_select {X : Type*} [Fintype X] (μ : X → Measure ℝ)
    [∀ x, IsProbabilityMeasure (μ x)] (i : X) :
    MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => Function.update p.2 i (p.1 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  classical
  let sel (j : X) (x : ℝ × ℝ) := if j = i then x.1 else x.2
  have each (j : X) : MeasurePreserving (sel j) ((μ j).prod (μ j)) (μ j) := by
    by_cases h : j = i
    · simpa [sel,h] using (measurePreserving_fst (μ := μ j) (ν := μ j))
    · simpa [sel,h] using (measurePreserving_snd (μ := μ j) (ν := μ j))
  have H := (measurePreserving_pi _ _ each).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ X μ μ).symm
  rw [Measure.infinitePi_eq_pi]
  convert H using 1
  funext p j
  by_cases h : j = i
  · subst j
    simp [sel]
    rfl
  · simp [sel,Function.update_of_ne h,h]
    rfl

variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm_resampleB (J : Market B S) (hJ : J.IsValid) (i : B) :
    MeasurePreserving (fun p : Profile B S × Profile B S => updateBuyer p.2 i (p.1.1 i))
      ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let μ := Measure.infinitePi J.buyerLaw
  let ν := Measure.infinitePi J.sellerLaw
  exact ((bm_select J.buyerLaw i).prod (measurePreserving_snd (μ := ν) (ν := ν))).comp (bm_shuffle μ ν)

theorem bm_resampleS (J : Market B S) (hJ : J.IsValid) (j : S) :
    MeasurePreserving (fun p : Profile B S × Profile B S => updateSeller p.2 j (p.1.2 j))
      ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let μ := Measure.infinitePi J.buyerLaw
  let ν := Measure.infinitePi J.sellerLaw
  exact ((measurePreserving_snd (μ := μ) (ν := μ)).prod (bm_select J.sellerLaw j)).comp (bm_shuffle μ ν)

theorem bm6_rev_interim (J : Market B S) (hJ : J.IsValid) (A : Mechanism J) (had : A.Admissible) :
    A.Rev = (∑ i, ∫ θ, A.interimPayB i (θ.1 i) ∂typeMeasure J) +
      (∑ j, ∫ θ, A.interimPayS j (θ.2 j) ∂typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have int (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure J) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable, ?_⟩
    apply lt_of_le_of_lt _ had.1
    apply lintegral_mono
    intro θ
    change ‖A.pay θ u‖ₑ ≤ _
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.le_tsum (f := fun v => ENNReal.ofReal |A.pay θ v|) u
  have step {f : Profile B S × Profile B S → Profile B S}
      (hh : MeasurePreserving f ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J))
      (u : B ⊕ S) :
      (∫ θ, A.pay θ u ∂typeMeasure J) = ∫ x, ∫ y, A.pay (f (x,y)) u ∂typeMeasure J ∂typeMeasure J := by
    have hi := (hh.integrable_comp (A.pay_meas u).aestronglyMeasurable).mpr (int u)
    calc
      _ = ∫ p, A.pay (f p) u ∂(typeMeasure J).prod (typeMeasure J) := by
        have hh' := integral_map (μ := (typeMeasure J).prod (typeMeasure J)) hh.measurable.aemeasurable (f := fun θ => A.pay θ u) (A.pay_meas u).aestronglyMeasurable
        rwa [hh.map_eq] at hh'
      _ = _ := integral_prod _ hi
  unfold Mechanism.Rev
  rw [show (fun θ => ∑' u : B ⊕ S, A.pay θ u) = (fun θ => ∑ u : B ⊕ S, A.pay θ u) by
    funext θ; exact tsum_fintype _]
  rw [integral_finsetSum _ fun u _ => int u,Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => step (bm_resampleB J hJ i) (.inl i)
  · exact Finset.sum_congr rfl fun j _ => step (bm_resampleS J hJ j) (.inr j)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

noncomputable def bm6_reprice {J : Market B S} (A : Mechanism J)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, (D u).Finite) : Mechanism J :=
  { A with
    pay := fun θ u => match u with
      | .inl i => bm6_charge (D (.inl i)) (buyerEnvelopePay (D (.inl i)) (A.interimXB i)) (θ.1 i)
      | .inr j => bm6_charge (D (.inr j)) (sellerEnvelopePay (D (.inr j)) (A.interimXS j)) (θ.2 j)
    pay_meas := fun u => by
      cases u with
      | inl i => exact (bm6_meas_charge _ (hD _) _).comp ((measurable_pi_apply i).comp measurable_fst)
      | inr j => exact (bm6_meas_charge _ (hD _) _).comp ((measurable_pi_apply j).comp measurable_snd) }

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

private theorem bm_chord_bounds (D : Finset ℝ) (q u : ℝ → ℝ)
    (hm : MonotoneOn q (D : Set ℝ))
    (hadj : ∀ a ∈ D, ∀ b ∈ D, a < b → (∀ k ∈ D, a < k → b ≤ k) →
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b)
    (a : ℝ) (ha : a ∈ D) (b : ℝ) (hb : b ∈ D) (hab : a ≤ b) :
    (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
  classical
  let P (t : ℝ) := D.filter (· < t)
  suffices h : ∀ n t, (P t).card = n → t ∈ D → a ≤ t →
      (t-a)*q a ≤ u t-u a ∧ u t-u a ≤ (t-a)*q t from h _ _ rfl hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hD hat
    rcases hat.lt_or_eq with hlt|rfl
    · have hP : (P t).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hlt⟩⟩
      let k := (P t).max' hP
      have hk : k ∈ P t := Finset.max'_mem _ _
      have hkD := Finset.mem_filter.mp hk
      have hak : a ≤ k := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha,hlt⟩)
      have hnext : ∀ z ∈ D, k < z → t ≤ z := by
        intro z hz hkz
        by_contra! hzt
        exact hkz.not_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hz,hzt⟩))
      have hc : (P k).card < n := by
        rw [← ht]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_of_subset (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          (Finset.mem_filter.mp hz).2.trans hkD.2⟩) |>.mpr
        exact ⟨k,hk,by simp [P]⟩
      obtain ⟨hl,hu⟩ := ih _ hc k rfl hkD.1 hak
      obtain ⟨hl',hu'⟩ := hadj k hkD.1 t hD hkD.2 hnext
      have hqa := mul_le_mul_of_nonneg_left (hm ha hkD.1 hak) (sub_nonneg.mpr hkD.2.le)
      have hqb := mul_le_mul_of_nonneg_left (hm hkD.1 hD hkD.2.le) (sub_nonneg.mpr hak)
      exact ⟨by nlinarith only [hl,hl',hqa],by nlinarith only [hu,hu',hqb]⟩
    · simp

theorem bm_finite_buyer_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmBuyUtil D q t r ≤ bmBuyUtil D q t t := by
  let u (v : ℝ) := bmBuyUtil D q v v
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
    have h1 := bm_buyer_adjacent D q ha hb lt h
    have h2 := mul_le_mul_of_nonneg_left (hm ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u bmBuyUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D q u hm ha r hr t ht h).1
    unfold u bmBuyUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D q u hm ha t ht r hr h).2
    unfold u bmBuyUtil at *
    nlinarith only [h1]

theorem bm_finite_seller_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmSellUtil D q t r ≤ bmSellUtil D q t t := by
  let u (v : ℝ) := bmSellUtil D q v v
  let g (v : ℝ) := -q v
  have hg : MonotoneOn g (D : Set ℝ) := fun _ ha _ hb h => neg_le_neg (hm ha hb h)
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*g a ≤ u b-u a ∧ u b-u a ≤ (b-a)*g b := by
    have hp : ∀ z ∈ D, z < b → z ≤ a := by
      intro z hz hz'
      exact le_of_not_gt (fun haz => hz'.not_ge (h z hz haz))
    have h1 := bm_seller_adjacent D q ha hb lt hp
    have h2 := mul_le_mul_of_nonneg_left (hg ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u g bmSellUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D g u hg ha r hr t ht h).1
    unfold u g bmSellUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D g u hg ha t ht r hr h).2
    unfold u g bmSellUtil at *
    nlinarith only [h1]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm_finite_buyer_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmBuyUtil D q t t := by
  classical
  let a := D.min' ⟨t,ht⟩
  have ha : a ∈ D := D.min'_mem _
  have hl : a ≤ t := D.min'_le t ht
  have he : {x : ℝ | x ∈ D ∧ x < a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.min'_le x h.1))
  have hbase : buyerRent (D : Set ℝ) q a = 0 := by simp [buyerRent,D.finite_toSet,he]
  have hbest := bm_finite_buyer_ic D q hm t ht a ha
  unfold bmBuyUtil buyerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

theorem bm_finite_seller_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmSellUtil D q t t := by
  classical
  let a := D.max' ⟨t,ht⟩
  have ha : a ∈ D := D.max'_mem _
  have hl : t ≤ a := D.le_max' t ht
  have he : {x : ℝ | x ∈ D ∧ a < x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.le_max' x h.1))
  have hbase : sellerRent (D : Set ℝ) q a = 0 := by simp [sellerRent,D.finite_toSet,he]
  have hbest := bm_finite_seller_ic D q hm t ht a ha
  unfold bmSellUtil sellerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bmIntervalChord {l u : ℝ} {q : ℝ → ℝ} (hm : MonotoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q a ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q b := by
  have hInt := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable (μ:=volume)
  have h₁ := intervalIntegral.integral_mono_on (f := fun _ => q a) (g := q) hab intervalIntegrable_const hInt
    (fun t ht => hm ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ ht.1)
  have h₂ := intervalIntegral.integral_mono_on (f := q) (g := fun _ => q b) hab hInt intervalIntegrable_const
    (fun t ht => hm ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro h₁ h₂

private theorem bmIntervalAntiChord {l u : ℝ} {q : ℝ → ℝ} (hm : AntitoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q b ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q a := by
  have h := bmIntervalChord (q:=fun t => -q t) (fun _ ha _ hb h => neg_le_neg (hm ha hb h)) ha hb hab
  simp only [intervalIntegral.integral_neg] at h
  exact ⟨by nlinarith only [h.2], by nlinarith only [h.1]⟩

theorem bm_interval_buyer_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : MonotoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    t*q r - buyerEnvelopePay (Icc l u) q r ≤ t*q t - buyerEnvelopePay (Icc l u) q t := by
  simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite hlu).not_finite,csInf_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalChord hm hr ht h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl hr) (hInt hr ht)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalChord hm ht hr h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl ht) (hInt ht hr)
    nlinarith only [hc,hadd]

theorem bm_interval_seller_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : AntitoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    -(t*q r) - sellerEnvelopePay (Icc l u) q r ≤ -(t*q t) - sellerEnvelopePay (Icc l u) q t := by
  simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite hlu).not_finite,csSup_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hu : u ∈ Icc l u := right_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalAntiChord hm hr ht h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hr ht) (hInt ht hu)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalAntiChord hm ht hr h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt ht hr) (hInt hr hu)
    nlinarith only [hc,hadd]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

/-- On each auxiliary domain, normalized envelope transfers and monotone interim allocations
implement truthfulness and nonnegative truthful utility. -/
theorem bm_normalized_ic_ir (hJ : J.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, (D z).Finite ∨ D z = Icc l u)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hmB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) :
    A.IsBICOn D ∧ A.IsIIROn D := by
  classical
  have hb (i : B) (t r : ℝ) (ht : t ∈ D (.inl i)) (hr : r ∈ D (.inl i)) :
      A.utilB i t r ≤ A.utilB i t t ∧ 0 ≤ A.utilB i t t := by
    simp only [Mechanism.utilB,bm_intpayB hJ D hdom A henv i r hr,bm_intpayB hJ D hdom A henv i t ht]
    by_cases hf : (D (.inl i)).Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_buyer_ic G _ (he ▸ hmB i) t ht' r hr',
        bm_finite_buyer_ir G _ (he ▸ hmB i) (bm_interimXB_nonneg A i) t ht'⟩
    · have he := (hD (.inl i)).resolve_left hf
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_buyer_ic lt _ (he ▸ hmB i) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite lt).not_finite,csInf_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).1 (bm_interimXB_nonneg A i)
  have hs (j : S) (t r : ℝ) (ht : t ∈ D (.inr j)) (hr : r ∈ D (.inr j)) :
      A.utilS j t r ≤ A.utilS j t t ∧ 0 ≤ A.utilS j t t := by
    simp only [Mechanism.utilS,bm_intpayS hJ D hdom A henv j r hr,bm_intpayS hJ D hdom A henv j t ht]
    by_cases hf : (D (.inr j)).Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_seller_ic G _ (he ▸ hmS j) t ht' r hr',
        bm_finite_seller_ir G _ (he ▸ hmS j) (bm_interimXS_nonneg A j) t ht'⟩
    · have he := (hD (.inr j)).resolve_left hf
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_seller_ic lt _ (he ▸ hmS j) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite lt).not_finite,csSup_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).2 (bm_interimXS_nonneg A j)
  exact ⟨⟨fun i t ht r hr => (hb i t r ht hr).1,fun j t ht r hr => (hs j t r ht hr).1⟩,
    fun i t ht => (hb i t t ht ht).2,fun j t ht => (hs j t t ht ht).2⟩
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm38_regularized_bound (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hB : ∀ i, I.buyerLaw i ∈ 𝔅) (hS : ∀ j, I.sellerLaw j ∈ 𝔖) :
    let K := regularizedMarket α I
    K.IsValid ∧ Valpha I α = Valpha K α ∧ FB I ≤ FB K ∧
      ∃ D : B ⊕ S → Set ℝ, (∀ u, IsNaturalDomain (K.law u) (D u)) ∧
        ((β * (FB K).toReal : ℝ) : EReal) ≤ ValphaOn K D α := by
  classical
  let K := regularizedMarket α I
  have hb i := (h𝔅 _ (hB i)).1
  have hs j := (h𝔖 _ (hS j)).2.1
  obtain ⟨hr,hval,hfb⟩ := proposition_3_7 α hα I hI hb hs
  choose DS τ hnat hweak using fun j => bm38_seller_domain (hs j) (fun h => (hr j h).1)
  have hK : K.IsValid := by
    refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,hI.buyerLaw_prob,?_⟩
    intro j
    rcases hnat j with ⟨hf,_⟩ | ⟨_,_,_,hl,_⟩
    · exact hf.1
    · exact hl.2.2.1
  let DB := fun i => atoms (I.buyerLaw i)
  let D := Sum.elim DB DS
  have hd (u : B ⊕ S) : IsNaturalDomain (K.law u) (D u) := by
    cases u with
    | inl i => exact Or.inl ⟨hb i,rfl⟩
    | inr j => exact hnat j
  refine ⟨hK,hval,hfb,D,hd,?_⟩
  have rules (i : B) (j : S) :
      ∃ z : Set ℝ → ℝ → ℝ → ℝ, IsCapCompatible (DB i) (DS j) z ∧
        ∀ κ : Set ℝ, IsCap (DS j) κ → ∀ x ∈ DB i,
          β * ∫ c in κ, max (x - c) 0 ∂(K.sellerLaw j) ≤
          typewise α (DB i) (DS j) (K.sellerLaw j) (z κ) x := by
    let A := (bm_finite_atoms (hb i)).1.toFinset
    let v : Fin A.card → ℝ := A.orderEmbOfFin rfl
    have hv : StrictMono v := (A.orderEmbOfFin rfl).strictMono
    have he : Set.range v = DB i := by simp [v,A,DB]
    have hbil' (w : Fin A.card → ℝ) (hw : ∀ ℓ, 0 < w ℓ) (hsum : ∑ ℓ, w ℓ = 1)
        (κ : Set ℝ) (hc : IsCap (DS j) κ) (hp : 0 < K.sellerLaw j κ) :
        ((β * (FB (bilateral (finiteLaw v w) (ProbabilityTheory.cond (K.sellerLaw j) κ))).toReal : ℝ) : EReal) ≤
          Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond (K.sellerLaw j) κ)) α := by
      obtain ⟨hwf,hwa⟩ := bm38_weights v w hw hsum
      exact hbil _ ((h𝔅 _ (hB i)).2 _ hwf (hwa.trans he)) _
        (bm38_cap_mem h𝔖 (hS j) (mem_ae_iff.mpr (bm38_natural_aux (hnat j)).2) hc hp)
    obtain ⟨z,hz,hv'⟩ := theorem_3_5 α β hα hβ _ _ _ (hweak j) v hv hbil'
    rw [he] at hz hv'
    refine ⟨z,hz,?_⟩
    intro κ hc x hx
    rw [← he] at hx
    obtain ⟨ℓ,rfl⟩ := hx
    exact hv' κ hc ℓ
  choose z hcompat hbound using rules
  exact theorem_3_2 α β hα hβ K hK D (fun u => bm38_natural_aux (hd u))
    (fun e _ => z e.1 e.2) (fun e _ _ _ => hcompat e.1 e.2)
    (fun e _ _ _ => hbound e.1 e.2)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm38_reprice_properties (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, (D u).Finite) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (had : A.Admissible) (hbic : A.IsBICOn D)
    (hir : A.IsIIROn D) :
    let R := bm6_reprice A D hD
    R.Admissible ∧ (∀ i, MonotoneOn (R.interimXB i) (D (.inl i))) ∧
      (∀ j, AntitoneOn (R.interimXS j) (D (.inr j))) ∧ R.IsNormalizedEnvelope D ∧
      A.GFT = R.GFT ∧ A.Rev ≤ R.Rev := by
  classical
  let R := bm6_reprice A D hD
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hInt (f : Profile B S → ℝ) := bm6_int_any (bm6_dom_finite D hD) hdom f
  have hm := bm6_bic_mono A hbic
  refine ⟨bm6_admissible J hJ D hD hdom R,
    hm.1,
    hm.2, ?_,rfl,?_⟩
  · intro θ hθ
    exact ⟨fun i => if_pos (hθ.1 i),fun j => if_pos (hθ.2 j)⟩
  · rw [bm6_rev_interim J hJ A had]
    change _ ≤ ∫ θ, ∑' u : B ⊕ S, R.pay θ u ∂typeMeasure J
    simp only [tsum_fintype,Fintype.sum_sum_type]
    rw [integral_add (hInt _) (hInt _),integral_finsetSum _ (fun _ _ => hInt _),
      integral_finsetSum _ (fun _ _ => hInt _)]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i _
      apply integral_mono_ae (hInt _) (hInt _)
      filter_upwards [hdom] with θ hθ
      have hi := bm6_buyer_rent_le (D (.inl i)) (hD _) (A.interimXB i)
        (fun t => A.utilB i t t) (fun t ht => hir.1 i t ht)
        (fun v hv t ht _ => by
          have h := hbic.1 i v hv t ht
          unfold Mechanism.utilB at *
          linarith) (θ.1 i) (hθ.1 i)
      change _ ≤ bm6_charge _ _ _
      rw [bm6_charge, if_pos (hθ.1 i),buyerEnvelopePay]
      unfold Mechanism.utilB at hi
      linarith
    · apply Finset.sum_le_sum
      intro j _
      apply integral_mono_ae (hInt _) (hInt _)
      filter_upwards [hdom] with θ hθ
      have hj := bm6_seller_rent_le (D (.inr j)) (hD _) (A.interimXS j)
        (fun t => A.utilS j t t) (fun t ht => hir.2 j t ht)
        (fun v hv t ht _ => by
          have h := hbic.2 j v hv t ht
          unfold Mechanism.utilS at *
          linarith) (θ.2 j) (hθ.2 j)
      change _ ≤ bm6_charge _ _ _
      rw [bm6_charge,if_pos (hθ.2 j),sellerEnvelopePay]
      unfold Mechanism.utilS at hj
      linarith
theorem bm38_finite_whole (K : Market B S) (hK : K.IsValid) (D : B ⊕ S → Set ℝ)
    (hf : ∀ u, IsFiniteSupport (K.law u)) (hd : ∀ u, IsNaturalDomain (K.law u) (D u))
    (α : ℝ) (hα : 0 ≤ α) : ValphaOn K D α ≤ Valpha K α := by
  classical
  have hdf (u) : (D u).Finite := by
    rw [bm_buyer_atoms_domain (hf u) (hd u)]
    exact (bm_finite_atoms (hf u)).1
  have hdom := bmDomain_ae K hK D (fun u => mem_ae_iff.mpr (bm38_natural_aux (hd u)).2)
  apply iSup_le; intro A
  apply iSup_le; rintro ⟨had,hbic,hir⟩
  let R := bm6_reprice A D hdf
  obtain ⟨hr,hmB,hmS,henv,hg,hrev⟩ := bm38_reprice_properties K hK D hdf hdom A had hbic hir
  have hn := bm_normalized_ic_ir hK 0 0 le_rfl D (fun u => Or.inl (hdf u)) hdom R henv hmB hmS
  apply le_trans _ (bm38_extend_normalized K hK hd (fun i => hf (.inl i)) α R hr hn.1 hn.2 henv)
  apply EReal.coe_le_coe_iff.mpr
  exact add_le_add hg.le (mul_le_mul_of_nonneg_left hrev hα)

theorem bm38_regularized_finite (α : ℝ) {F : Measure ℝ} (hf : IsFiniteSupport F)
    (hp : IsProbabilityMeasure (regularize α F)) : IsFiniteSupport (regularize α F) := by
  classical
  refine ⟨hp,(Finset.range (nAtoms F)).image (reconCost α F),?_⟩
  simp only [regularize,if_pos hf,reconLaw,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have h : reconCost α F i ∈ (Finset.range (nAtoms F)).image (reconCost α F) := Finset.mem_image_of_mem _ hi
  simp only [Measure.smul_apply,Measure.dirac_apply]
  rw [Set.indicator_of_notMem (show reconCost α F i ∉ ((↑((Finset.range (nAtoms F)).image (reconCost α F)) : Set ℝ)ᶜ) from fun he => he h),smul_zero]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm38_bound (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    (I : Market B S) (hI : I.IsValid) (hB : ∀ i, I.buyerLaw i ∈ 𝔅) (hS : ∀ j, I.sellerLaw j ∈ 𝔖)
    (h_ext : let K := regularizedMarket α I
      ∀ D : B ⊕ S → Set ℝ, K.IsValid → (∀ u, IsNaturalDomain (K.law u) (D u)) → ValphaOn K D α ≤ Valpha K α) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  let K := regularizedMarket α I
  obtain ⟨hK,heq,hfb,D,hd,hbound⟩ := bm38_regularized_bound α β hα hβ 𝔖 𝔅 h𝔖 h𝔅 hbil I hI hB hS
  have hfin := bm38_fb_finite K hK (fun u => bm38_natural_aux (hd u))
  rw [heq]
  exact le_trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hfb) hβ)) (hbound.trans (h_ext D hK hd))
end BilatMatch
end

section
open MeasureTheory Filter BilatMatch

/-- Conditioning a positive-mass part of a finite seller's reconstructed law
is finite atomic. Normalization of the *unconditioned* reconstructed law is
unnecessary for this assertion. -/
private theorem bm_finite_seller_class (α : ℝ) :
    BilatMatch.IsSellerClass α {μ | BilatMatch.IsFiniteSupport μ} := by
  classical
  intro μ hμ
  change BilatMatch.IsFiniteSupport μ at hμ
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨s, hs⟩ := hμ.2
  obtain ⟨lo, hlo⟩ := s.finite_toSet.bddBelow
  obtain ⟨hi, hhi⟩ := s.finite_toSet.bddAbove
  refine ⟨⟨max (-lo) hi, ?_⟩, Or.inl hμ, ?_⟩
  · apply measure_mono_null _ hs
    intro x hx hxs
    apply hx
    have lower : -(max (-lo) hi) ≤ lo := by linarith only [le_max_left (-lo) hi]
    exact ⟨lower.trans (hlo hxs),
      (hhi hxs).trans (le_max_right _ _)⟩
  · intro κ _ hκ
    rw [BilatMatch.regularize, if_pos hμ] at hκ ⊢
    let R := BilatMatch.reconLaw α μ
    let K := (Finset.range (BilatMatch.nAtoms μ)).image (BilatMatch.reconCost α μ)
    have hRlt : R Set.univ < ⊤ := by
      dsimp only [R, BilatMatch.reconLaw]
      rw [Measure.finsetSum_apply]
      simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.sum_lt_top]
        using (fun k (_ : k ∈ Finset.range (BilatMatch.nAtoms μ)) =>
          measure_lt_top μ {BilatMatch.sortedAtom μ k})
    have hRnull : R (↑K : Set ℝ)ᶜ = 0 := by
      dsimp only [R, BilatMatch.reconLaw]
      rw [Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      have hmem : BilatMatch.reconCost α μ k ∈ K := Finset.mem_image_of_mem _ hk
      simp only [Measure.smul_apply, Measure.dirac_apply]
      have hn : BilatMatch.reconCost α μ k ∉ (↑K : Set ℝ)ᶜ := fun h => h hmem
      rw [Set.indicator_of_notMem hn, smul_zero]
    change BilatMatch.IsFiniteSupport (ProbabilityTheory.cond R κ)
    refine ⟨ProbabilityTheory.cond_isProbabilityMeasure_of_finite hκ.ne'
        ((measure_mono (Set.subset_univ κ)).trans_lt hRlt).ne, K, ?_⟩
    rw [ProbabilityTheory.cond_apply' K.finite_toSet.measurableSet.compl]
    simp only [measure_mono_null Set.inter_subset_right hRnull, mul_zero]

private theorem bm_finite_market (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbil : ∀ GB GS : Measure ℝ, IsFiniteSupport GB → IsFiniteSupport GS →
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  apply BilatMatch.lemma_B_6 α β hα hβ I hI hfin
  intro GB GS hB hS
  let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
  change FB J < ⊤ → _
  intro hJfin
  have hJ : J.IsValid :=
    ⟨hI.family_matching, hI.family_nonempty, hI.family_downward,
     fun i => (hB i).1, fun j => (hS j).1⟩
  let C : Set (Measure ℝ) := {μ | IsFiniteSupport μ}
  have hBC : IsBuyerClass C := fun _ hF => ⟨hF, fun _ hG _ => hG⟩
  apply bm38_bound α β hα hβ C C (bm_finite_seller_class α) hBC
    (fun GB hGB GS hGS => hbil GB GS hGB hGS) J hJ hB hS
  intro K D hK hd
  apply bm38_finite_whole K hK D _ hd α hα
  rintro (i|j)
  · exact hB i
  · exact bm38_regularized_finite α (hS j) (hK.sellerLaw_prob j)

private theorem bm_exhaust (T : Type*) [Countable T] :
    ∃ F : ℕ → Finset T, Monotone F ∧ ∀ t, ∃ n, t ∈ F n := by
  classical
  let K := (Set.to_countable (Set.univ : Set T)).finiteExhaustion
  refine ⟨fun n => (K.finite n).toFinset, ?_, ?_⟩
  · intro m n h t ht
    exact (K.finite n).mem_toFinset.mpr (K.mono h ((K.finite m).mem_toFinset.mp ht))
  · intro t
    have ht : t ∈ ⋃ n, K n := by simp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact ⟨n, (K.finite n).mem_toFinset.mpr hn⟩

private theorem bm_restrict_valid {B S : Type*} {I : BilatMatch.Market B S}
    (hI : I.IsValid) (b : Set B) (s : Set S) : (I.restrict b s).IsValid := by
  classical
  refine ⟨?_, ?_, ?_, (fun i => hI.buyerLaw_prob i.val), (fun j => hI.sellerLaw_prob j.val)⟩
  · intro M hM
    obtain ⟨hsub, hpair⟩ := hI.family_matching _ hM
    constructor
    · intro e he
      exact hsub (Set.mem_image_of_mem _ he)
    · intro e he f hf heq
      have hab := hpair _ (Set.mem_image_of_mem _ he) _ (Set.mem_image_of_mem _ hf)
        (heq.imp (congrArg Subtype.val) (congrArg Subtype.val))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
  · obtain ⟨M, hM⟩ := hI.family_nonempty
    refine ⟨∅, ?_⟩
    change Prod.map Subtype.val Subtype.val '' (∅ : Set (b × s)) ∈ I.family
    rw [Set.image_empty]
    exact hI.family_downward M hM ∅ (Set.empty_subset _)
  · intro M hM N hNM
    exact hI.family_downward _ hM _ (Set.image_mono hNM)

open BilatMatch in
theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbil : ∀ GB GS : Measure ℝ, IsFiniteSupport GB → IsFiniteSupport GS →
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  classical
  obtain ⟨Bn, hBm, hBx⟩ := bm_exhaust B
  obtain ⟨Sn, hSm, hSx⟩ := bm_exhaust S
  obtain ⟨⟨hmono, hlim⟩, _, hlo⟩ :=
    BilatMatch.lemma_B_9 I hI hfin Bn Sn hBm hSm hBx hSx
  apply le_of_tendsto' (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.mul ((ENNReal.tendsto_toReal hfin.ne).comp hlim)))
  intro n
  exact (bm_finite_market α β hα hβ hbil
    (I.restrict (Bn n : Set B) (Sn n : Set S))
    (bm_restrict_valid hI _ _) (lt_of_le_of_lt (hmono.ge_of_tendsto hlim n) hfin)).trans
    ((hlo n).1 α hα)
end
