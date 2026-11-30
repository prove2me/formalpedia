-- Prove2me | solution 3 for BilatMatch.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:30:37.261121+00:00
-- url     : https://prove2.me/submissions/cc64ad84-a566-4b42-bae3-7fae9fd4a644

import Definitions.hex_c1.hex_de.Def_BilatMatch_submarket
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Mathlib
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral
import Definitions.hex_2d.hex_5d.Def_BilatMatch_sellerCost
import Definitions.hex_af.hex_14.Def_BilatMatch_typewise
import Definitions.hex_c4.hex_71.Def_BilatMatch_massLagrangian
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses
import Definitions.hex_d8.hex_1b.Def_BilatMatch_canonicalMax
import Definitions.hex_f0.hex_78.Def_BilatMatch_envelope

namespace ProofB9
open _root_.BilatMatch

/-! ### Profile projection and measurability -/

open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Projection to any two sets of agents preserves their joint law. -/
theorem bm_restrict_map (I : Market B S) (hI : I.IsValid) (D : Set B) (T : Set S) :
    MeasurePreserving (restrictProfile (Bn := D) (Sn := T))
      (typeMeasure I) (typeMeasure (I.restrict D T)) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have b : MeasurePreserving (fun (x : B → ℝ) (i : D) => x i.val)
      (Measure.infinitePi I.buyerLaw) (Measure.infinitePi (fun i : D => I.buyerLaw i)) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict' I.buyerLaw⟩
  have s : MeasurePreserving (fun (x : S → ℝ) (j : T) => x j.val)
      (Measure.infinitePi I.sellerLaw) (Measure.infinitePi (fun j : T => I.sellerLaw j)) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict' I.sellerLaw⟩
  exact b.prod s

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

open MeasureTheory
/-! ### First best as a supremum over finite feasible edge sets -/

namespace BMFirstBest
open BilatMatch

variable {B S : Type*}

private noncomputable def wt (θ : Profile B S) (e : B × S) : ENNReal :=
  ENNReal.ofReal (θ.1 e.1 - θ.2 e.2)

noncomputable def profileFB (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, wt θ e

private theorem profileFB_fin (I : Market B S)
    (hd : ∀ M ∈ I.family, ∀ M' : Set (B × S), M' ⊆ M → M' ∈ I.family)
    (θ : Profile B S) :
    profileFB I θ = ⨆ (T : Finset (B × S)) (_ : (T : Set _) ∈ I.family), ∑ e ∈ T, wt θ e := by
  classical
  unfold profileFB
  apply le_antisymm
  · refine iSup₂_le fun M hM => ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let T := s.map (Function.Embedding.subtype (· ∈ M))
    have hT : (T : Set _) ∈ I.family := hd M hM T (by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
      exact a.2)
    calc
      (∑ e ∈ s, wt θ e) = ∑ e ∈ T, wt θ e := by simp [T]
      _ ≤ _ := le_iSup₂_of_le T hT le_rfl
  · refine iSup₂_le fun T hT => ?_
    apply le_iSup₂_of_le (T : Set _) hT
    exact (T.tsum_subtype (wt θ)).symm.le

private theorem measurable_wt (e : B × S) : Measurable (fun θ : Profile B S => wt θ e) :=
  ((measurable_pi_apply e.1).comp measurable_fst |>.sub ((measurable_pi_apply e.2).comp measurable_snd)).ennreal_ofReal

theorem profileFB_meas [Countable B] [Countable S] (I : Market B S)
    (hd : ∀ M ∈ I.family, ∀ M' : Set (B × S), M' ⊆ M → M' ∈ I.family) :
    Measurable (profileFB I) := by
  simp_rw [show profileFB I = fun θ => ⨆ (T : Finset (B × S)) (_ : (T : Set _) ∈ I.family),
      ∑ e ∈ T, wt θ e by funext θ; exact profileFB_fin I hd θ]
  exact Measurable.iSup fun T => Measurable.iSup fun _ => Finset.measurable_fun_sum T fun e _ => measurable_wt e

private theorem restDownward (I : Market B S) (hI : I.IsValid) (D : Set B) (T : Set S) :
    ∀ M ∈ (I.restrict D T).family, ∀ M' : Set (D × T), M' ⊆ M → M' ∈ (I.restrict D T).family := by
  intro M hM M' hsub
  exact hI.family_downward _ hM _ (Set.image_mono hsub)

private def inc (D : Set B) (T : Set S) : D × T ↪ B × S :=
  (Function.Embedding.subtype (· ∈ D)).prodMap (Function.Embedding.subtype (· ∈ T))

private theorem rest_formula (I : Market B S) (hI : I.IsValid) (θ : Profile B S) (D : Set B) (T : Set S) :
    profileFB (I.restrict D T) (restrictProfile θ) =
      ⨆ (s : Finset (B × S)) (_ : (s : Set _) ∈ I.family) (_ : ∀ e ∈ s, e.1 ∈ D ∧ e.2 ∈ T),
        ∑ e ∈ s, wt θ e := by
  classical
  rw [profileFB_fin _ (restDownward I hI D T)]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    have hs' : ((s.map (inc D T) : Finset _) : Set (B × S)) ∈ I.family := by
      rw [Finset.coe_map]
      exact hs
    have hb : ∀ e ∈ s.map (inc D T), e.1 ∈ D ∧ e.2 ∈ T := by
      intro e he
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_map.mp he
      exact ⟨i.2,j.2⟩
    apply le_iSup_of_le (s.map (inc D T))
    apply le_iSup_of_le hs'
    apply le_iSup_of_le hb
    simp only [Finset.sum_map]
    rfl
  · refine iSup_le fun s => iSup_le fun hs => iSup_le fun hb => ?_
    let unmap : s ↪ D × T := {
      toFun := fun e => (⟨e.val.1,(hb e.val e.2).1⟩, ⟨e.val.2,(hb e.val e.2).2⟩)
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact congrArg (inc D T) hab }
    let t := s.attach.map unmap
    have hst : (inc D T) '' (t : Set (D × T)) = (s : Set (B × S)) := by
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he'
        exact a.2
      · intro he
        exact ⟨unmap ⟨e,he⟩, Finset.mem_map.mpr ⟨⟨e,he⟩, s.mem_attach _, rfl⟩, rfl⟩
    apply le_iSup₂_of_le t (show (t : Set _) ∈ (I.restrict D T).family from show (inc D T) '' (t : Set _) ∈ I.family by rwa [hst])
    change _ ≤ ∑ e ∈ s.attach.map unmap, _
    rw [Finset.sum_map]
    change _ ≤ ∑ e ∈ s.attach, wt θ e.val
    rw [Finset.sum_attach]

theorem profileFB_mono (I : Market B S) (hI : I.IsValid) (θ : Profile B S)
    {D D' : Set B} {T T' : Set S} (hD : D ⊆ D') (hT : T ⊆ T') :
    profileFB (I.restrict D T) (restrictProfile θ) ≤ profileFB (I.restrict D' T') (restrictProfile θ) := by
  rw [rest_formula I hI, rest_formula I hI]
  refine iSup_le fun s => iSup_le fun hs => iSup_le fun hb => ?_
  exact le_iSup_of_le s <| le_iSup_of_le hs <| le_iSup_of_le
    (fun e he => And.intro (hD (hb e he).1) (hT (hb e he).2)) le_rfl

theorem profileFB_exhaust (I : Market B S) (hI : I.IsValid) (θ : Profile B S)
    (Bn : ℕ → Finset B) (Sn : ℕ → Finset S) (hBmono : Monotone Bn) (hSmono : Monotone Sn)
    (hBex : ∀ i, ∃ n, i ∈ Bn n) (hSex : ∀ j, ∃ n, j ∈ Sn n) :
    (⨆ n, profileFB (I.restrict (Bn n : Set B) (Sn n : Set S)) (restrictProfile θ)) = profileFB I θ := by
  classical
  simp_rw [rest_formula I hI]
  rw [profileFB_fin I hI.family_downward]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => iSup_le fun _ => ?_
    exact le_iSup₂_of_le s hs le_rfl
  · refine iSup₂_le fun s hs => ?_
    have hb : ∀ᶠ n in Filter.atTop, ∀ e ∈ s, e.1 ∈ Bn n ∧ e.2 ∈ Sn n := by
      apply (Filter.eventually_all_finset s).2
      intro e he
      obtain ⟨i,hi⟩ := hBex e.1
      obtain ⟨j,hj⟩ := hSex e.2
      exact (Filter.eventually_ge_atTop (max i j)).mono fun k hk =>
        ⟨hBmono ((le_max_left i j).trans hk) hi, hSmono ((le_max_right i j).trans hk) hj⟩
    obtain ⟨n,hn⟩ := hb.exists
    exact le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le hn le_rfl)))

theorem convergence [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (Bn : ℕ → Finset B) (Sn : ℕ → Finset S) (hBmono : Monotone Bn) (hSmono : Monotone Sn)
    (hBex : ∀ i, ∃ n, i ∈ Bn n) (hSex : ∀ j, ∃ n, j ∈ Sn n) :
    Monotone (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) ∧
      Filter.Tendsto (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) Filter.atTop (nhds (FB I)) := by
  let f (n : ℕ) (θ : Profile B S) :=
    profileFB (I.restrict (Bn n : Set B) (Sn n : Set S)) (restrictProfile θ)
  have hp n := bm_restrict_map I hI (Bn n : Set B) (Sn n : Set S)
  have hm n := profileFB_meas (I.restrict (Bn n : Set B) (Sn n : Set S)) (restDownward I hI _ _)
  have hfm (n : ℕ) : Measurable (f n) := (hm n).comp (hp n).measurable
  have hfv (n : ℕ) : FB (I.restrict (Bn n : Set B) (Sn n : Set S)) = ∫⁻ θ, f n θ ∂typeMeasure I :=
    ((hp n).lintegral_comp (hm n)).symm
  have hmono : Monotone f := fun a b hab θ => profileFB_mono I hI θ (hBmono hab) (hSmono hab)
  have hmono' : Monotone (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) := by
    intro a b hab
    change FB _ ≤ FB _
    rw [hfv a, hfv b]
    exact lintegral_mono (hmono hab)
  refine ⟨hmono', ?_⟩
  convert tendsto_atTop_iSup hmono' using 2
  change (∫⁻ θ, profileFB I θ ∂typeMeasure I) = _
  simp_rw [hfv]
  rw [← lintegral_iSup hfm hmono]
  exact lintegral_congr fun θ => (profileFB_exhaust I hI θ Bn Sn hBmono hSmono hBex hSex).symm

end BMFirstBest

open MeasureTheory
namespace BilatMatch
variable {B S : Type*}

private theorem bm_meas_rp (b : Set B) (s : Set S) :
    Measurable (restrictProfile (Bn := b) (Sn := s)) := by
  unfold restrictProfile
  fun_prop

private theorem bm_ext_mem {b : Set B} {s : Set S} (M : Set (b × s))
    (i : b) (j : s) :
    (i.val,j.val) ∈ Prod.map Subtype.val Subtype.val '' M ↔ (i,j) ∈ M := by
  constructor
  · rintro ⟨⟨k,l⟩, hk, he⟩
    have hki : k = i := Subtype.ext (congrArg Prod.fst he)
    have hlj : l = j := Subtype.ext (congrArg Prod.snd he)
    simpa only [hki, hlj] using hk
  · exact Set.mem_image_of_mem _

noncomputable def bm_ext (I : Market B S) (b : Set B) (s : Set S) (A : Mechanism (I.restrict b s)) :
    Mechanism I := by
  classical
  refine {
    alloc := fun θ ω => Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω
    alloc_mem := fun θ ω => A.alloc_mem (restrictProfile θ) ω
    alloc_meas := ?_
    pay := fun θ u => match u with
      | .inl i => if h : i ∈ b then A.pay (restrictProfile θ) (.inl ⟨i,h⟩) else 0
      | .inr j => if h : j ∈ s then A.pay (restrictProfile θ) (.inr ⟨j,h⟩) else 0
    pay_meas := ?_ }
  · rintro ⟨i,j⟩
    by_cases h : i ∈ b ∧ j ∈ s
    · have hm := (A.alloc_meas (⟨i,h.1⟩,⟨j,h.2⟩)).preimage
          (((bm_meas_rp b s).comp measurable_fst).prodMk measurable_snd)
      convert hm using 1
      ext p
      exact bm_ext_mem _ ⟨i,h.1⟩ ⟨j,h.2⟩
    · convert MeasurableSet.empty (α := Profile B S × unitInterval) using 1
      ext p
      constructor
      · rintro ⟨⟨k,l⟩, _, he⟩
        have hk : k.val = i := congrArg Prod.fst he
        have hl : l.val = j := congrArg Prod.snd he
        exact (h ⟨hk ▸ k.property, hl ▸ l.property⟩).elim
      · simp
  · rintro (i|j)
    · by_cases h : i ∈ b
      · simpa [h, Function.comp_def] using (A.pay_meas (.inl ⟨i,h⟩)).comp (bm_meas_rp b s)
      · simp [h]
    · by_cases h : j ∈ s
      · simpa [h, Function.comp_def] using (A.pay_meas (.inr ⟨j,h⟩)).comp (bm_meas_rp b s)
      · simp [h]

theorem bm_ext_x {I : Market B S} {b : Set B} {s : Set S} (A : Mechanism (I.restrict b s))
    (i : b) (j : s) (θ : Profile B S) :
    (bm_ext I b s A).x (i.val,j.val) θ = A.x (i,j) (restrictProfile θ) := by
  unfold Mechanism.x
  congr 2
  ext ω
  exact bm_ext_mem _ i j

theorem bm_ext_x_out {I : Market B S} {b : Set B} {s : Set S} (A : Mechanism (I.restrict b s))
    (e : B × S) (he : ¬ (e.1 ∈ b ∧ e.2 ∈ s)) (θ : Profile B S) :
    (bm_ext I b s A).x e θ = 0 := by
  unfold Mechanism.x
  suffices h : {ω | e ∈ (bm_ext I b s A).alloc θ ω} = ∅ by simp [h]
  ext ω
  constructor
  · rintro ⟨⟨i,j⟩, _, hij⟩
    exact (he (hij ▸ ⟨i.property,j.property⟩)).elim
  · simp
end BilatMatch

open MeasureTheory
open scoped ENNReal

namespace BilatMatch

variable {B S : Type*} {I : Market B S} {b : Set B} {s : Set S}
variable {V : Type*} [AddCommMonoid V] [TopologicalSpace V] 

private theorem bmSumImage {a c : Type*} (e : a → c) (he : Function.Injective e)
    (f : c → V) (g : a → V) (hEq : ∀ u, f (e u) = g u)
    (hZero : ∀ u, u ∉ Set.range e → f u = 0) :
    ∑' u, f u = ∑' u, g u := by
  rw [← he.tsum_eq]
  · exact tsum_congr hEq
  · intro u hu
    exact not_not.mp (fun h => hu (hZero u h))

open Classical in
private theorem bmPaySum (A : Mechanism (I.restrict b s)) (A' : Mechanism I)
    (hb : ∀ θ i, A'.pay θ (.inl i) = if h : i ∈ b then A.pay (restrictProfile θ) (.inl ⟨i,h⟩) else 0)
    (hs : ∀ θ j, A'.pay θ (.inr j) = if h : j ∈ s then A.pay (restrictProfile θ) (.inr ⟨j,h⟩) else 0)
    (θ : Profile B S) (F : ℝ → V) (hF : F 0 = 0) :
    ∑' u, F (A'.pay θ u) = ∑' v, F (A.pay (restrictProfile θ) v) := by
  classical
  let e : b ⊕ s → B ⊕ S := Sum.map Subtype.val Subtype.val
  apply bmSumImage e (Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩)
  · rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · simp [e, hb, hi]
    · simp [e, hs, hj]
  · rintro (i | j) hout
    · have h : i ∉ b := fun hi => hout ⟨.inl ⟨i,hi⟩, rfl⟩
      simp [hb, h, hF]
    · have h : j ∉ s := fun hj => hout ⟨.inr ⟨j,hj⟩, rfl⟩
      simp [hs, h, hF]

private theorem bmEdgeSum (A : Mechanism (I.restrict b s)) (A' : Mechanism I)
    (hx : ∀ (i : b) (j : s) θ, A'.x (i.val, j.val) θ = A.x (i,j) (restrictProfile θ))
    (hz : ∀ (e : B × S), ¬(e.1 ∈ b ∧ e.2 ∈ s) → ∀ θ, A'.x e θ = 0)
    (θ : Profile B S) (F : ℝ → V) (hF : F 0 = 0) :
    ∑' u : I.edges, F ((θ.1 u.1.1 - θ.2 u.1.2) * A'.x u θ) =
    ∑' v : (I.restrict b s).edges,
      F (((restrictProfile (Bn := b) (Sn := s) θ).1 v.1.1 - (restrictProfile (Bn := b) (Sn := s) θ).2 v.1.2) * A.x v (restrictProfile θ)) := by
  classical
  let e : (I.restrict b s).edges → I.edges := fun v => ⟨(v.1.1.val,v.1.2.val),v.2⟩
  have he : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun w : I.edges => w.val.1) huv
    · exact congrArg (fun w : I.edges => w.val.2) huv
  apply bmSumImage e he
  · intro u
    simp only [e, hx]
    rfl
  · intro u hout
    have ho : ¬(u.1.1 ∈ b ∧ u.1.2 ∈ s) := by
      intro h
      exact hout ⟨⟨(⟨u.1.1,h.1⟩,⟨u.1.2,h.2⟩),u.2⟩,rfl⟩
    rw [hz u ho, mul_zero, hF]

private theorem bmIntRestrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {r : α → β} (hp : MeasurePreserving r μ ν)
    (f : β → ℝ) (hf : Measurable f) : ∫ x, f (r x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem bmLinRestrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {r : α → β} (hp : MeasurePreserving r μ ν)
    (f : β → ℝ≥0∞) (hf : Measurable f) : ∫⁻ x, f (r x) ∂μ = ∫⁻ y, f y ∂ν := by
  rw [← hp.map_eq, lintegral_map hf hp.measurable]

open Classical in
theorem bmAccounting [Countable B] [Countable S]
    (A : Mechanism (I.restrict b s)) (A' : Mechanism I)
    (hp : MeasurePreserving (restrictProfile (Bn := b) (Sn := s)) (typeMeasure I)
      (typeMeasure (I.restrict b s)))
    (hm : ∀ e, Measurable (A.x e))
    (hb : ∀ θ i, A'.pay θ (.inl i) = if h : i ∈ b then A.pay (restrictProfile θ) (.inl ⟨i,h⟩) else 0)
    (hs : ∀ θ j, A'.pay θ (.inr j) = if h : j ∈ s then A.pay (restrictProfile θ) (.inr ⟨j,h⟩) else 0)
    (hx : ∀ (i : b) (j : s) θ, A'.x (i.val, j.val) θ = A.x (i,j) (restrictProfile θ))
    (hz : ∀ (e : B × S), ¬(e.1 ∈ b ∧ e.2 ∈ s) → ∀ θ, A'.x e θ = 0)
    (hA : A.Admissible) :
    (∫⁻ θ, ∑' u : B ⊕ S, ENNReal.ofReal |A'.pay θ u| ∂typeMeasure I) < ⊤ ∧
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A'.x e θ| ∂typeMeasure I) < ⊤ ∧
    A'.GFT = A.GFT ∧ A'.Rev = A.Rev := by
  classical
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal |t|
  have hF : F 0 = 0 := by simp [F]
  have mF : Measurable F := ENNReal.measurable_ofReal.comp measurable_id.abs
  have me (v : (I.restrict b s).edges) : Measurable (fun θ : Profile b s =>
      (θ.1 v.1.1 - θ.2 v.1.2) * A.x v θ) :=
    by
    apply Measurable.mul _ (hm v.val)
    apply Measurable.sub
    · exact (measurable_pi_apply v.val.1).comp measurable_fst
    · exact (measurable_pi_apply v.val.2).comp measurable_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∫⁻ θ, ∑' u, F (A'.pay θ u) ∂typeMeasure I) < ⊤
    simp_rw [bmPaySum A A' hb hs _ F hF]
    exact lt_of_eq_of_lt (bmLinRestrict hp (fun θ => ∑' u, F (A.pay θ u)) (Measurable.tsum fun u => mF.comp (A.pay_meas u))) hA.1
  · change (∫⁻ θ, ∑' e : I.edges, F ((θ.1 e.1.1 - θ.2 e.1.2) * A'.x e θ) ∂typeMeasure I) < ⊤
    simp_rw [bmEdgeSum A A' hx hz _ F hF]
    exact lt_of_eq_of_lt (bmLinRestrict hp (fun θ => ∑' v : (I.restrict b s).edges, F ((θ.1 v.1.1 - θ.2 v.1.2) * A.x v θ)) (Measurable.tsum fun v => mF.comp (me v))) hA.2.1
  · unfold Mechanism.GFT Mechanism.gftIntegrand
    calc
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun θ => bmEdgeSum A A' hx hz θ id rfl))
      _ = _ := bmIntRestrict hp _ (Measurable.tsum me)
  · unfold Mechanism.Rev
    calc
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun θ => bmPaySum A A' hb hs θ id rfl))
      _ = _ := bmIntRestrict hp _ (Measurable.tsum A.pay_meas)

end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {I : Market B S} {b : Set B} {s : Set S}

private theorem bm_ext_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {r : α → β} (hp : MeasurePreserving r μ ν)
    (f : β → ℝ) (hf : Measurable f) : ∫ x, f (r x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem bm_rp_updateB (θ : Profile B S) (i : b) (r : ℝ) :
    restrictProfile (Bn := b) (Sn := s) (updateBuyer θ i.val r) =
      updateBuyer (restrictProfile θ) i r := by
  classical
  apply Prod.ext
  · funext k
    simp only [restrictProfile, updateBuyer]
    by_cases h : k = i
    · subst k
      simp
    · have hn : k.val ≠ i.val := fun he => h (Subtype.ext he)
      simp [Function.update_of_ne, h, hn]
  · rfl

theorem bm_ext_xB (A : Mechanism (I.restrict b s)) (i : b) (θ : Profile B S) :
    (bm_ext I b s A).xB i.val θ = A.xB i (restrictProfile θ) := by
  unfold Mechanism.xB
  rw [← (Subtype.val_injective (p := fun k : S => k ∈ s)).tsum_eq]
  · exact tsum_congr fun j => bm_ext_x A i j θ
  · intro j hne
    by_contra ho
    have hj : j ∉ s := fun hm => ho ⟨⟨j,hm⟩,rfl⟩
    exact hne (bm_ext_x_out A (i.val,j) (fun h => hj h.2) θ)

theorem bm_ext_xB_out (A : Mechanism (I.restrict b s)) (i : B) (hi : i ∉ b) (θ : Profile B S) :
    (bm_ext I b s A).xB i θ = 0 := by
  unfold Mechanism.xB
  simp only [show ∀ j : S, (bm_ext I b s A).x (i,j) θ = 0 from
    fun j => bm_ext_x_out A (i,j) (fun h => hi h.1) θ, tsum_zero]

private theorem bm_ext_payupdB (A : Mechanism (I.restrict b s)) (i : b) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateBuyer θ i.val r) (.inl i.val) =
      A.pay (updateBuyer (restrictProfile θ) i r) (.inl i) := by
  classical
  simp [bm_ext, i.property, bm_rp_updateB]

private theorem bm_ext_payupdB_out (A : Mechanism (I.restrict b s)) (i : B) (hi : i ∉ b) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateBuyer θ i r) (.inl i) = 0 := by
  classical
  simp [bm_ext, hi]

private theorem bm_ext_utilB [Countable S] (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (i : b) (t r : ℝ) :
    (bm_ext I b s A).utilB i.val t r = A.utilB i t r := by
  have hp := bm_restrict_map I hI b s
  have hx : (bm_ext I b s A).interimXB i.val r = A.interimXB i r := by
    unfold Mechanism.interimXB
    simp only [bm_ext_xB, bm_rp_updateB]
    exact bm_ext_integral hp (fun θ => A.xB i (updateBuyer θ i r))
      ((bm_meas_xB A i).comp (bm_meas_updateB i r))
  have hpay : (bm_ext I b s A).interimPayB i.val r = A.interimPayB i r := by
    unfold Mechanism.interimPayB
    simp only [bm_ext_payupdB]
    exact bm_ext_integral hp (fun θ => A.pay (updateBuyer θ i r) (.inl i))
      ((A.pay_meas (.inl i)).comp (bm_meas_updateB i r))
  simp only [Mechanism.utilB, hx, hpay]

private theorem bm_ext_utilB_out (A : Mechanism (I.restrict b s)) (i : B) (hi : i ∉ b) (t r : ℝ) :
    (bm_ext I b s A).utilB i t r = 0 := by
  simp [Mechanism.utilB, Mechanism.interimXB, Mechanism.interimPayB,
    bm_ext_xB_out A i hi, bm_ext_payupdB_out A i hi]

private theorem bm_ext_integrableB (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (hA : A.Admissible) (i : B) (r : ℝ) :
    Integrable (fun θ => (bm_ext I b s A).pay (updateBuyer θ i r) (.inl i)) (typeMeasure I) := by
  classical
  by_cases hm : i ∈ b
  · let k : b := ⟨i,hm⟩
    change Integrable (fun θ => (bm_ext I b s A).pay (updateBuyer θ k.val r) (.inl k.val)) _
    simp only [bm_ext_payupdB]
    have hp := bm_restrict_map I hI b s
    have hk := hA.2.2.1 k r
    exact (hp.integrable_comp hk.aestronglyMeasurable).mpr hk
  · simp only [bm_ext_payupdB_out A i hm]
    exact integrable_zero _ _ _

private theorem bm_rp_updateS (θ : Profile B S) (j : s) (r : ℝ) :
    restrictProfile (Bn := b) (Sn := s) (updateSeller θ j.val r) =
      updateSeller (restrictProfile θ) j r := by
  classical
  apply Prod.ext
  · rfl
  · funext k
    simp only [restrictProfile, updateSeller]
    by_cases h : k = j
    · subst k
      simp
    · have hn : k.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [Function.update_of_ne, h, hn]

theorem bm_ext_xS (A : Mechanism (I.restrict b s)) (j : s) (θ : Profile B S) :
    (bm_ext I b s A).xS j.val θ = A.xS j (restrictProfile θ) := by
  unfold Mechanism.xS
  rw [← (Subtype.val_injective (p := fun k : B => k ∈ b)).tsum_eq]
  · exact tsum_congr fun i => bm_ext_x A i j θ
  · intro i hne
    by_contra ho
    have hj : i ∉ b := fun hm => ho ⟨⟨i,hm⟩,rfl⟩
    exact hne (bm_ext_x_out A (i,j.val) (fun h => hj h.1) θ)

theorem bm_ext_xS_out (A : Mechanism (I.restrict b s)) (j : S) (hi : j ∉ s) (θ : Profile B S) :
    (bm_ext I b s A).xS j θ = 0 := by
  unfold Mechanism.xS
  simp only [show ∀ i : B, (bm_ext I b s A).x (i,j) θ = 0 from
    fun i => bm_ext_x_out A (i,j) (fun h => hi h.2) θ, tsum_zero]

private theorem bm_ext_payupdS (A : Mechanism (I.restrict b s)) (j : s) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateSeller θ j.val r) (.inr j.val) =
      A.pay (updateSeller (restrictProfile θ) j r) (.inr j) := by
  classical
  simp [bm_ext, j.property, bm_rp_updateS]

private theorem bm_ext_payupdS_out (A : Mechanism (I.restrict b s)) (j : S) (hi : j ∉ s) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateSeller θ j r) (.inr j) = 0 := by
  classical
  simp [bm_ext, hi]

private theorem bm_ext_utilS [Countable B] (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (j : s) (t r : ℝ) :
    (bm_ext I b s A).utilS j.val t r = A.utilS j t r := by
  have hp := bm_restrict_map I hI b s
  have hx : (bm_ext I b s A).interimXS j.val r = A.interimXS j r := by
    unfold Mechanism.interimXS
    simp only [bm_ext_xS, bm_rp_updateS]
    exact bm_ext_integral hp (fun θ => A.xS j (updateSeller θ j r))
      ((bm_meas_xS A j).comp (bm_meas_updateS j r))
  have hpay : (bm_ext I b s A).interimPayS j.val r = A.interimPayS j r := by
    unfold Mechanism.interimPayS
    simp only [bm_ext_payupdS]
    exact bm_ext_integral hp (fun θ => A.pay (updateSeller θ j r) (.inr j))
      ((A.pay_meas (.inr j)).comp (bm_meas_updateS j r))
  simp only [Mechanism.utilS, hx, hpay]

private theorem bm_ext_utilS_out (A : Mechanism (I.restrict b s)) (j : S) (hi : j ∉ s) (t r : ℝ) :
    (bm_ext I b s A).utilS j t r = 0 := by
  simp [Mechanism.utilS, Mechanism.interimXS, Mechanism.interimPayS,
    bm_ext_xS_out A j hi, bm_ext_payupdS_out A j hi]

private theorem bm_ext_integrableS (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (hA : A.Admissible) (j : S) (r : ℝ) :
    Integrable (fun θ => (bm_ext I b s A).pay (updateSeller θ j r) (.inr j)) (typeMeasure I) := by
  classical
  by_cases hm : j ∈ s
  · let k : s := ⟨j,hm⟩
    change Integrable (fun θ => (bm_ext I b s A).pay (updateSeller θ k.val r) (.inr k.val)) _
    simp only [bm_ext_payupdS]
    have hp := bm_restrict_map I hI b s
    have hk := hA.2.2.2 k r
    exact (hp.integrable_comp hk.aestronglyMeasurable).mpr hk
  · simp only [bm_ext_payupdS_out A j hm]
    exact integrable_zero _ _ _

open Classical in
/-- The extension gives the participants their original interim utilities and the other agents zero. -/
theorem bm_extend_market [Countable B] [Countable S]
    (I : Market B S) (hI : I.IsValid) (b : Set B) (s : Set S) (A : Mechanism (I.restrict b s))
    (hA : A.Admissible) (hB : A.IsBICOn (wholeLine _ _)) (hR : A.IsIIROn (wholeLine _ _)) :
    ∃ A' : Mechanism I,
      (∀ θ ω, A'.alloc θ ω = Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω) ∧
      (∀ θ i, A'.pay θ (Sum.inl i) =
        if h : i ∈ b then A.pay (restrictProfile θ) (Sum.inl ⟨i,h⟩) else 0) ∧
      (∀ θ j, A'.pay θ (Sum.inr j) =
        if h : j ∈ s then A.pay (restrictProfile θ) (Sum.inr ⟨j,h⟩) else 0) ∧
      A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) ∧
      A'.GFT = A.GFT ∧ A'.Rev = A.Rev ∧ (0 ≤ A.Rev → 0 ≤ A'.Rev) := by
  classical
  let A' := bm_ext I b s A
  obtain ⟨hpay, hgains, hgft, hrev⟩ := bmAccounting A A' (bm_restrict_map I hI b s)
    (bm_meas_x A) (fun _ _ => rfl) (fun _ _ => rfl) (bm_ext_x A) (bm_ext_x_out A) hA
  refine ⟨A', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ⟨hpay,hgains,bm_ext_integrableB hI A hA,bm_ext_integrableS hI A hA⟩,
    ⟨?_,?_⟩, ⟨?_,?_⟩, hgft, hrev, fun hp => hrev ▸ hp⟩
  · intro i t ht r hr
    by_cases hi : i ∈ b
    · let k : b := ⟨i,hi⟩
      change (bm_ext I b s A).utilB k.val t r ≤ (bm_ext I b s A).utilB k.val t t
      simpa only [bm_ext_utilB hI] using (show A.utilB k t r ≤ A.utilB k t t from hB.1 k t ht r hr)
    · simp only [A',bm_ext_utilB_out A i hi,le_refl]
  · intro j t ht r hr
    by_cases hj : j ∈ s
    · let k : s := ⟨j,hj⟩
      change (bm_ext I b s A).utilS k.val t r ≤ (bm_ext I b s A).utilS k.val t t
      simpa only [bm_ext_utilS hI] using (show A.utilS k t r ≤ A.utilS k t t from hB.2 k t ht r hr)
    · simp only [A',bm_ext_utilS_out A j hj,le_refl]
  · intro i t ht
    by_cases hi : i ∈ b
    · let k : b := ⟨i,hi⟩
      change 0 ≤ (bm_ext I b s A).utilB k.val t t
      simpa only [bm_ext_utilB hI] using (show 0 ≤ A.utilB k t t from hR.1 k t ht)
    · simp only [A',bm_ext_utilB_out A i hi,le_refl]
  · intro j t ht
    by_cases hj : j ∈ s
    · let k : s := ⟨j,hj⟩
      change 0 ≤ (bm_ext I b s A).utilS k.val t t
      simpa only [bm_ext_utilS hI] using (show 0 ≤ A.utilS k t t from hR.2 k t ht)
    · simp only [A',bm_ext_utilS_out A j hj,le_refl]

end BilatMatch

open MeasureTheory
namespace BilatMatch

/-- Matching every admissible outcome in the large market preserves both supremum bounds. -/
theorem bm_benchmark_mono {B S U V : Type*} (J : Market U V) (I : Market B S)
    (h : ∀ A : Mechanism J, A.Admissible → A.IsBICOn (wholeLine U V) → A.IsIIROn (wholeLine U V) →
      ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
        A'.IsIIROn (wholeLine B S) ∧ A'.GFT = A.GFT ∧ A'.Rev = A.Rev) :
    (∀ α : ℝ, 0 ≤ α → Valpha J α ≤ Valpha I α) ∧ SB J ≤ SB I := by
  constructor
  · intro α _
    unfold Valpha ValphaOn
    refine iSup_le fun A => iSup_le fun ⟨ha,hb,hr⟩ => ?_
    obtain ⟨A',ha',hb',hr',hg,hm⟩ := h A ha hb hr
    apply le_iSup_of_le A'
    apply le_iSup_of_le (And.intro ha' (And.intro hb' hr'))
    simp only [hg, hm, le_refl]
  · unfold SB SBOn
    refine iSup_le fun A => iSup_le fun ⟨ha,hb,hr,hw⟩ => ?_
    obtain ⟨A',ha',hb',hr',hg,hm⟩ := h A ha hb hr
    apply le_iSup_of_le A'
    apply le_iSup_of_le (And.intro ha' (And.intro hb' (And.intro hr' (hm.symm ▸ hw))))
    simp only [hg, le_refl]

end BilatMatch

open BilatMatch MeasureTheory
open Classical in
/-- Extension from finite submarkets and convergence of first best (Lemma B.9). -/
theorem proven {B S : Type*} [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (_hfin : FB I < ⊤) (Bn : ℕ → Finset B) (Sn : ℕ → Finset S) (hBmono : Monotone Bn)
    (hSmono : Monotone Sn) (hBex : ∀ i, ∃ n, i ∈ Bn n) (hSex : ∀ j, ∃ n, j ∈ Sn n) :
    (Monotone (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) ∧
      Filter.Tendsto (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) Filter.atTop
        (nhds (FB I))) ∧
    (∀ n : ℕ, ∀ A : Mechanism (I.restrict (Bn n : Set B) (Sn n : Set S)), A.Admissible →
      A.IsBICOn (wholeLine _ _) → A.IsIIROn (wholeLine _ _) →
      ∃ A' : Mechanism I,
        (∀ θ ω, A'.alloc θ ω = Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω) ∧
        (∀ θ i, A'.pay θ (Sum.inl i) =
          if h : i ∈ (Bn n : Set B) then A.pay (restrictProfile θ) (Sum.inl ⟨i, h⟩) else 0) ∧
        (∀ θ j, A'.pay θ (Sum.inr j) =
          if h : j ∈ (Sn n : Set S) then A.pay (restrictProfile θ) (Sum.inr ⟨j, h⟩) else 0) ∧
        A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) ∧
        A'.GFT = A.GFT ∧ A'.Rev = A.Rev ∧ (0 ≤ A.Rev → 0 ≤ A'.Rev)) ∧
    (∀ n : ℕ, (∀ α : ℝ, 0 ≤ α →
        Valpha (I.restrict (Bn n : Set B) (Sn n : Set S)) α ≤ Valpha I α) ∧
      SB (I.restrict (Bn n : Set B) (Sn n : Set S)) ≤ SB I) := by
  classical
  refine ⟨BMFirstBest.convergence I hI Bn Sn hBmono hSmono hBex hSex, ?_⟩
  have hext : (∀ n : ℕ, ∀ A : Mechanism (I.restrict (Bn n : Set B) (Sn n : Set S)), A.Admissible →
      A.IsBICOn (wholeLine _ _) → A.IsIIROn (wholeLine _ _) →
      ∃ A' : Mechanism I,
        (∀ θ ω, A'.alloc θ ω = Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω) ∧
        (∀ θ i, A'.pay θ (Sum.inl i) =
          if h : i ∈ (Bn n : Set B) then A.pay (restrictProfile θ) (Sum.inl ⟨i, h⟩) else 0) ∧
        (∀ θ j, A'.pay θ (Sum.inr j) =
          if h : j ∈ (Sn n : Set S) then A.pay (restrictProfile θ) (Sum.inr ⟨j, h⟩) else 0) ∧
        A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) ∧
        A'.GFT = A.GFT ∧ A'.Rev = A.Rev ∧ (0 ≤ A.Rev → 0 ≤ A'.Rev)) := by
    intro n A ha hb hr
    obtain ⟨A', alloc, payB, payS, properties⟩ :=
      bm_extend_market I hI (Bn n : Set B) (Sn n : Set S) A ha hb hr
    refine ⟨A', alloc, ?_, ?_, properties⟩
    · intro θ i
      rw [payB]
      by_cases hi : i ∈ (Bn n : Set B) <;> simp [hi]
    · intro θ j
      rw [payS]
      by_cases hj : j ∈ (Sn n : Set S) <;> simp [hj]
  refine ⟨hext, ?_⟩
  intro n
  apply bm_benchmark_mono
  intro A ha hb hr
  obtain ⟨A', _, _, _, ha', hb', hr', hg, hm, _⟩ := hext n A ha hb hr
  exact ⟨A', ha', hb', hr', hg, hm⟩
end ProofB9

namespace ProofB6
open _root_.BilatMatch

section
open MeasureTheory ProbabilityTheory

namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

noncomputable def bm6_condMarket (I : Market B S) (E : B ⊕ S → Set ℝ) : Market B S :=
  I.withLaws (fun u => ProbabilityTheory.cond (I.law u) (E u))

noncomputable def bm6_activeMass (I : Market B S) (E : B ⊕ S → Set ℝ) : ENNReal :=
  (∏ i : B, I.buyerLaw i (E (.inl i))) * (∏ j : S, I.sellerLaw j (E (.inr j)))

theorem bm6_cond_valid (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ u, I.law u (E u) ≠ 0) : (bm6_condMarket I E).IsValid := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,fun i => ?_,fun j => ?_⟩
  · exact cond_isProbabilityMeasure (μ := I.buyerLaw i) (hp (.inl i))
  · exact cond_isProbabilityMeasure (μ := I.sellerLaw j) (hp (.inr j))

theorem bm6_cond_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (E : ι → Set ℝ) (hE : ∀ i, μ i (E i) ≠ 0) :
    (Measure.infinitePi μ).restrict (Set.univ.pi E) =
      (∏ i, μ i (E i)) • Measure.infinitePi (fun i => ProbabilityTheory.cond (μ i) (E i)) := by
  let : ∀ i, IsProbabilityMeasure (ProbabilityTheory.cond (μ i) (E i)) := fun i => cond_isProbabilityMeasure (hE i)
  rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro f hf
  rw [Measure.smul_apply,smul_eq_mul, Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel (hE i) (measure_ne_top (μ i) (E i)),one_mul]

theorem bm6_cond_profile (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ u, I.law u (E u) ≠ 0) :
    (typeMeasure I).restrict (domainProfiles E) =
      (bm6_activeMass I E) • typeMeasure (bm6_condMarket I E) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hJ := bm6_cond_valid I hI E hp
  let : ∀ i, IsProbabilityMeasure ((bm6_condMarket I E).buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure ((bm6_condMarket I E).sellerLaw j) := hJ.sellerLaw_prob
  have hset : domainProfiles E =
      (Set.univ.pi (fun i => E (.inl i))) ×ˢ (Set.univ.pi (fun j => E (.inr j))) := by
    ext θ
    simp [domainProfiles]
  unfold typeMeasure
  rw [hset,← Measure.prod_restrict]
  rw [bm6_cond_pi I.buyerLaw (fun i => E (.inl i)) (fun i => hp (.inl i)),
    bm6_cond_pi I.sellerLaw (fun j => E (.inr j)) (fun j => hp (.inr j))]
  change ((_ : ENNReal) • Measure.infinitePi (bm6_condMarket I E).buyerLaw).prod
    ((_ : ENNReal) • Measure.infinitePi (bm6_condMarket I E).sellerLaw) = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rfl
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
open MeasureTheory ProbabilityTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

open Classical in
private theorem bm6_update_mapB (I : Market B S) (hI : I.IsValid)
    (i : B) (r : ℝ) : (typeMeasure I).map (fun θ => updateBuyer θ i r) =
      (Measure.infinitePi (fun j => if j = i then Measure.dirac r else I.buyerLaw j)).prod
        (Measure.infinitePi I.sellerLaw) := by
  classical
  let f (j : B) (x : ℝ) := if j = i then r else x
  let g (_ : S) := id (α := ℝ)
  have hf (j) : Measurable (f j) := by by_cases h : j = i <;> simp [f,h] <;> fun_prop
  have hg (j) : Measurable (g j) := measurable_id
  have hm := (bm_map_preserving I hI f g hf hg).map_eq
  convert hm using 1
  · congr 1; funext θ; apply Prod.ext
    · funext j; simp [updateBuyer, Function.update_apply, bmMapProfile, f]
    · rfl
  · let : ∀ k, IsProbabilityMeasure (I.buyerLaw k) := hI.buyerLaw_prob
    change _ = (Measure.infinitePi (fun j => (I.buyerLaw j).map (f j))).prod
      (Measure.infinitePi fun j => (I.sellerLaw j).map (g j))
    congr 2
    · funext j
      by_cases e : j = i
      · simp [f,e, Measure.map_const]
      · simpa [f,e] using (Measure.map_id (μ := I.buyerLaw j)).symm
    · funext j; exact Measure.map_id.symm

open Classical in
private theorem bm6_update_mapS (I : Market B S) (hI : I.IsValid)
    (j : S) (r : ℝ) : (typeMeasure I).map (fun θ => updateSeller θ j r) =
      (Measure.infinitePi I.buyerLaw).prod
        (Measure.infinitePi (fun k => if k = j then Measure.dirac r else I.sellerLaw k)) := by
  classical
  let f (_ : B) := id (α := ℝ)
  let g (k : S) (x : ℝ) := if k = j then r else x
  have hf (i) : Measurable (f i) := measurable_id
  have hg (k) : Measurable (g k) := by by_cases h : k = j <;> simp [g,h] <;> fun_prop
  have hm := (bm_map_preserving I hI f g hf hg).map_eq
  convert hm using 1
  · congr 1; funext θ; apply Prod.ext
    · rfl
    · funext k; simp [updateSeller,Function.update_apply,bmMapProfile,g]
  · let : ∀ k, IsProbabilityMeasure (I.sellerLaw k) := hI.sellerLaw_prob
    change _ = (Measure.infinitePi (fun i => (I.buyerLaw i).map (f i))).prod
      (Measure.infinitePi fun k => (I.sellerLaw k).map (g k))
    congr 2
    · funext i; exact Measure.map_id.symm
    · funext k; by_cases e : k = j
      · simp [g,e,Measure.map_const]
      · simpa [g,e] using (Measure.map_id (μ := I.sellerLaw k)).symm

open Classical in
def bm6_omit (E : B ⊕ S → Set ℝ) (u : B ⊕ S) (v : B ⊕ S) : Set ℝ :=
  if v = u then Set.univ else E v

theorem bm6_gateB (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ) (hp : ∀ u, I.law u (E u) ≠ 0)
    (i : B) (r : ℝ) (f : Profile B S → ℝ) (hf : Measurable f)
    (hz : ∀ θ ∉ domainProfiles E, f θ = 0) :
    (∫ θ, f (updateBuyer θ i r) ∂typeMeasure I) =
      (bm6_activeMass I (bm6_omit E (.inl i))).toReal *
      ∫ θ, f (updateBuyer θ i r) ∂typeMeasure (bm6_condMarket I E) := by
  classical
  let E' := bm6_omit E (.inl i)
  let : ∀ k, IsProbabilityMeasure (I.buyerLaw k) := hI.buyerLaw_prob
  have hp' (u) : I.law u (E' u) ≠ 0 := by
    by_cases h : u = .inl i
    · subst u; simp [E',bm6_omit,Market.law]
    · simpa [E',bm6_omit,h] using hp u
  have hr : ∀ θ ∉ domainProfiles E', f (updateBuyer θ i r) = 0 := by
    intro θ h
    apply hz
    intro hh
    apply h
    constructor
    · intro k
      by_cases hk : k = i
      · subst k; simp [E',bm6_omit]
      · simpa [E',bm6_omit,updateBuyer,Function.update_of_ne hk,hk] using hh.1 k
    · intro j; simpa [E',bm6_omit,updateBuyer] using hh.2 j
  have hm : Measurable (fun θ : Profile B S => updateBuyer θ i r) := by unfold updateBuyer; fun_prop
  have hmap : (typeMeasure (bm6_condMarket I E')).map (fun θ => updateBuyer θ i r) =
      (typeMeasure (bm6_condMarket I E)).map (fun θ => updateBuyer θ i r) := by
    rw [bm6_update_mapB _ (bm6_cond_valid I hI E' hp'), bm6_update_mapB _ (bm6_cond_valid I hI E hp)]
    have hb : (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E').buyerLaw k) =
        (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E).buyerLaw k) := by
      funext k; by_cases hk : k = i <;> simp [hk,bm6_condMarket,Market.withLaws,E',bm6_omit]
    have hs : (bm6_condMarket I E').sellerLaw = (bm6_condMarket I E).sellerLaw := by
      funext j; simp [bm6_condMarket,Market.withLaws,E',bm6_omit]
    rw [hb,hs]
  have heq : (∫ θ, f (updateBuyer θ i r) ∂typeMeasure (bm6_condMarket I E')) =
      ∫ θ, f (updateBuyer θ i r) ∂typeMeasure (bm6_condMarket I E) := by
    calc
      _ = ∫ θ, f θ ∂(typeMeasure (bm6_condMarket I E')).map (fun z => updateBuyer z i r) :=
        (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmap,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  calc
    _ = ∫ θ in domainProfiles E', f (updateBuyer θ i r) ∂typeMeasure I :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hr).symm
    _ = _ := by rw [bm6_cond_profile I hI E' hp',integral_smul_measure]; exact congrArg (_ * ·) heq

theorem bm6_gateS (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ) (hp : ∀ u, I.law u (E u) ≠ 0)
    (i : S) (r : ℝ) (f : Profile B S → ℝ) (hf : Measurable f)
    (hz : ∀ θ ∉ domainProfiles E, f θ = 0) :
    (∫ θ, f (updateSeller θ i r) ∂typeMeasure I) =
      (bm6_activeMass I (bm6_omit E (.inr i))).toReal *
      ∫ θ, f (updateSeller θ i r) ∂typeMeasure (bm6_condMarket I E) := by
  classical
  let E' := bm6_omit E (.inr i)
  let : ∀ k, IsProbabilityMeasure (I.sellerLaw k) := hI.sellerLaw_prob
  have hp' (u) : I.law u (E' u) ≠ 0 := by
    by_cases h : u = .inr i
    · subst u; simp [E',bm6_omit,Market.law]
    · simpa [E',bm6_omit,h] using hp u
  have hr : ∀ θ ∉ domainProfiles E', f (updateSeller θ i r) = 0 := by
    intro θ h
    apply hz
    intro hh
    apply h
    constructor
    · intro j; simpa [E',bm6_omit,updateSeller] using hh.1 j
    · intro k
      by_cases hk : k = i
      · subst k; simp [E',bm6_omit]
      · simpa [E',bm6_omit,updateSeller,Function.update_of_ne hk,hk] using hh.2 k
  have hm : Measurable (fun θ : Profile B S => updateSeller θ i r) := by unfold updateSeller; fun_prop
  have hmap : (typeMeasure (bm6_condMarket I E')).map (fun θ => updateSeller θ i r) =
      (typeMeasure (bm6_condMarket I E)).map (fun θ => updateSeller θ i r) := by
    rw [bm6_update_mapS _ (bm6_cond_valid I hI E' hp'), bm6_update_mapS _ (bm6_cond_valid I hI E hp)]
    have hb : (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E').sellerLaw k) =
        (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E).sellerLaw k) := by
      funext k; by_cases hk : k = i <;> simp [hk,bm6_condMarket,Market.withLaws,E',bm6_omit]
    have hs : (bm6_condMarket I E').buyerLaw = (bm6_condMarket I E).buyerLaw := by
      funext j; simp [bm6_condMarket,Market.withLaws,E',bm6_omit]
    rw [hb,hs]
  have heq : (∫ θ, f (updateSeller θ i r) ∂typeMeasure (bm6_condMarket I E')) =
      ∫ θ, f (updateSeller θ i r) ∂typeMeasure (bm6_condMarket I E) := by
    calc
      _ = ∫ θ, f θ ∂(typeMeasure (bm6_condMarket I E')).map (fun z => updateSeller z i r) :=
        (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmap,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  calc
    _ = ∫ θ in domainProfiles E', f (updateSeller θ i r) ∂typeMeasure I :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hr).symm
    _ = _ := by rw [bm6_cond_profile I hI E' hp',integral_smul_measure]; exact congrArg (_ * ·) heq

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
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm6_gate_ic (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ u, I.law u (E u) ≠ 0) (T : ReportTranslation B S) (hT : T.active = domainProfiles E)
    (J : Market B S) (hF : J.family = I.family) (A : Mechanism J)
    (hic : (T.lift (bm6_condMarket I E) J (bm6_cond_valid I hI E hp) hF A).IsBICOn (wholeLine B S))
    (hir : (T.lift (bm6_condMarket I E) J (bm6_cond_valid I hI E hp) hF A).IsIIROn (wholeLine B S)) :
    (T.lift I J hI hF A).IsBICOn (wholeLine B S) ∧ (T.lift I J hI hF A).IsIIROn (wholeLine B S) := by
  classical
  let M := T.lift I J hI hF A
  let K := bm6_condMarket I E
  let N := T.lift K J (bm6_cond_valid I hI E hp) hF A
  let c (u) := (bm6_activeMass I (bm6_omit E u)).toReal
  have hxb (i : B) (r : ℝ) : M.interimXB i r = c (.inl i) * N.interimXB i r := by
    apply bm6_gateB I hI E hp i r (M.xB i) (bm_meas_xB M i)
    intro θ h
    rw [show M.xB i θ = _ from T.xB_eq hI hF A θ i]
    exact if_neg (hT.symm ▸ h)
  have hpb (i : B) (r : ℝ) : M.interimPayB i r = c (.inl i) * N.interimPayB i r := by
    apply bm6_gateB I hI E hp i r (fun θ => M.pay θ (.inl i)) (M.pay_meas _)
    intro θ h
    rw [show M.pay θ (.inl i) = _ from T.pay_eq hI hF A θ (.inl i)]
    exact if_neg (hT.symm ▸ h)
  have hxs (j : S) (r : ℝ) : M.interimXS j r = c (.inr j) * N.interimXS j r := by
    apply bm6_gateS I hI E hp j r (M.xS j) (bm_meas_xS M j)
    intro θ h
    rw [show M.xS j θ = _ from T.xS_eq hI hF A θ j]
    exact if_neg (hT.symm ▸ h)
  have hps (j : S) (r : ℝ) : M.interimPayS j r = c (.inr j) * N.interimPayS j r := by
    apply bm6_gateS I hI E hp j r (fun θ => M.pay θ (.inr j)) (M.pay_meas _)
    intro θ h
    rw [show M.pay θ (.inr j) = _ from T.pay_eq hI hF A θ (.inr j)]
    exact if_neg (hT.symm ▸ h)
  have hB (i : B) (t r : ℝ) : M.utilB i t r = c (.inl i) * N.utilB i t r := by
    simp only [Mechanism.utilB,hxb,hpb]; ring
  have hS (j : S) (t r : ℝ) : M.utilS j t r = c (.inr j) * N.utilS j t r := by
    simp only [Mechanism.utilS,hxs,hps]; ring
  change M.IsBICOn _ ∧ M.IsIIROn _
  constructor
  · constructor
    · intro i t ht r hr; rw [hB,hB]; exact mul_le_mul_of_nonneg_left (hic.1 i t ht r hr) ENNReal.toReal_nonneg
    · intro j t ht r hr; rw [hS,hS]; exact mul_le_mul_of_nonneg_left (hic.2 j t ht r hr) ENNReal.toReal_nonneg
  · constructor
    · intro i t ht; rw [hB]; exact mul_nonneg ENNReal.toReal_nonneg (hir.1 i t ht)
    · intro j t ht; rw [hS]; exact mul_nonneg ENNReal.toReal_nonneg (hir.2 j t ht)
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

theorem bm6_reprice_properties (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, (D u).Finite) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (had : A.Admissible) (hbic : A.IsBICOn (wholeLine _ _))
    (hir : A.IsIIROn (wholeLine _ _)) :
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
    (fun i => (hm.1 i).mono (Set.subset_univ _)),
    (fun j => (hm.2 j).mono (Set.subset_univ _)), ?_,rfl,?_⟩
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
        (fun t => A.utilB i t t) (fun t _ => hir.1 i t trivial)
        (fun v _ t _ _ => by
          have h := hbic.1 i v trivial t trivial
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
        (fun t => A.utilS j t t) (fun t _ => hir.2 j t trivial)
        (fun v _ t _ _ => by
          have h := hbic.2 j v trivial t trivial
          unfold Mechanism.utilS at *
          linarith) (θ.2 j) (hθ.2 j)
      change _ ≤ bm6_charge _ _ _
      rw [bm6_charge,if_pos (hθ.2 j),sellerEnvelopePay]
      unfold Mechanism.utilS at hj
      linarith
end BilatMatch
end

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

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch

def bmLevel (n : ℕ) : ℝ := (n : ℝ) + 1
private def bmLevelZ (n : ℕ) : ℤ := (n : ℤ) + 1
private theorem bm_castLevel (n : ℕ) : (bmLevelZ n : ℝ) = bmLevel n := by
  simp [bmLevelZ, bmLevel]

noncomputable def bmUniformGrid (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-(bmLevelZ n)^2) ((bmLevelZ n)^2)).image (fun k : ℤ => (k : ℝ) / bmLevel n)

private theorem bmLevel_pos (n : ℕ) : 0 < bmLevel n := by unfold bmLevel; positivity

private theorem bm_mem_uniform {n : ℕ} {k : ℤ} (hlo : -((bmLevelZ n)^2) ≤ k)
    (hhi : k ≤ (bmLevelZ n)^2) : (k : ℝ) / bmLevel n ∈ bmUniformGrid n :=
  Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)

theorem bm_grid_endpoints (n : ℕ) :
    -bmLevel n ∈ bmUniformGrid n ∧ bmLevel n ∈ bmUniformGrid n ∧
      (↑(bmUniformGrid n) : Set ℝ) ⊆ Set.Icc (-bmLevel n) (bmLevel n) := by
  have ha := bmLevel_pos n
  have hsq : -(bmLevelZ n)^2 ≤ (bmLevelZ n)^2 := by nlinarith [sq_nonneg (bmLevelZ n)]
  have hmin := bm_mem_uniform (n:=n) le_rfl hsq
  have hmax := bm_mem_uniform (n:=n) hsq le_rfl
  push_cast at hmin hmax
  rw [bm_castLevel] at hmin hmax
  constructor
  · convert hmin using 1
    field_simp
  constructor
  · convert hmax using 1
    field_simp
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
    have hlo' : -(bmLevel n)^2 ≤ (k:ℝ) := by rw [← bm_castLevel]; exact_mod_cast hlo
    have hhi' : (k:ℝ) ≤ (bmLevel n)^2 := by rw [← bm_castLevel]; exact_mod_cast hhi
    exact ⟨(le_div_iff₀ ha).mpr (by nlinarith), (div_le_iff₀ ha).mpr (by nlinarith)⟩

theorem bm_grid_rounding (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-bmLevel n) (bmLevel n)) :
    let G := (bmUniformGrid n : Set ℝ)
    (floorTo G t ∈ G ∧ floorTo G t ≤ t ∧ t - floorTo G t ≤ 1 / bmLevel n) ∧
    (ceilTo G t ∈ G ∧ t ≤ ceilTo G t ∧ ceilTo G t - t ≤ 1 / bmLevel n) := by
  classical
  let a := bmLevel n
  have ha : 0 < a := bmLevel_pos n
  have hlo : -(a^2) ≤ t*a := by nlinarith [mul_le_mul_of_nonneg_right ht.1 ha.le]
  have hhi : t*a ≤ a^2 := by nlinarith [mul_le_mul_of_nonneg_right ht.2 ha.le]
  have hlo' : (↑(-(bmLevelZ n)^2) : ℝ) ≤ t*a := by push_cast; rwa [bm_castLevel]
  have hhi' : t*a ≤ (↑((bmLevelZ n)^2) : ℝ) := by push_cast; rwa [bm_castLevel]
  let lo := ⌊t*a⌋
  let hi := ⌈t*a⌉
  have hl0 := Int.floor_le (t*a)
  have hl1 := Int.lt_floor_add_one (t*a)
  have hu0 := Int.le_ceil (t*a)
  have hu1 := Int.ceil_lt_add_one (t*a)
  have hlG : (lo : ℝ) / a ∈ bmUniformGrid n :=
    bm_mem_uniform (Int.le_floor.mpr hlo') (Int.cast_le.mp (hl0.trans hhi'))
  have huG : (hi : ℝ) / a ∈ bmUniformGrid n :=
    bm_mem_uniform (Int.cast_le.mp (hlo'.trans hu0)) (Int.ceil_le.mpr hhi')
  have hlt : (lo:ℝ)/a ≤ t := (div_le_iff₀ ha).mpr hl0
  have hut : t ≤ (hi:ℝ)/a := (le_div_iff₀ ha).mpr hu0
  have hfl := bm_floor_le (bmUniformGrid n) t ⟨_,hlG,hlt⟩
  have hlf : (lo:ℝ)/a ≤ floorTo (bmUniformGrid n : Set ℝ) t :=
    le_csSup ⟨t,fun _ hx => hx.2⟩ ⟨hlG,hlt⟩
  let T := (bmUniformGrid n).filter (t ≤ ·)
  have htT : T.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨huG,hut⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem T htT)
  have hy : ceilTo (bmUniformGrid n : Set ℝ) t = T.min' htT :=
    IsLeast.csInf_eq ⟨hmin,fun x hx => Finset.min'_le T x (Finset.mem_filter.mpr hx)⟩
  have huf : ceilTo (bmUniformGrid n : Set ℝ) t ≤ (hi:ℝ)/a :=
    csInf_le ⟨t,fun _ hx => hx.2⟩ ⟨huG,hut⟩
  refine ⟨⟨bm_floor_grid (bmUniformGrid n) t ⟨_,hlG,hlt⟩,hfl,?_⟩,
    ⟨hy ▸ hmin.1,hy ▸ hmin.2,?_⟩⟩
  · change t - _ ≤ 1/a
    apply (sub_le_sub_left hlf t).trans
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha]
    linarith
  · change _ - t ≤ 1/a
    apply (sub_le_sub_right huf t).trans
    rw [sub_le_iff_le_add, div_le_iff₀ ha]
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    linarith

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*}

private def bmP (n : ℕ) := proj (-bmLevel n) (bmLevel n)
private theorem bmPm (n : ℕ) : Measurable (bmP n) := by unfold bmP proj; fun_prop
private theorem bmPmem (n : ℕ) (t : ℝ) : bmP n t ∈ Set.Icc (-bmLevel n) (bmLevel n) := by
  have h : 0 ≤ bmLevel n := by unfold bmLevel; positivity
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

noncomputable def bmGridLaw (I : Market B S) (n : ℕ) (u : B ⊕ S) : Measure ℝ :=
  (I.law u).map (roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) u)

private theorem bmGridMapB (n : ℕ) (i : B) :
    roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) (.inl i) =
      floorTo (bmUniformGrid n : Set ℝ) ∘ bmP n := by
  funext x
  simp [roundMap, (bmUniformGrid n).finite_toSet, bmP]

private theorem bmGridMapS (n : ℕ) (j : S) :
    roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) (.inr j) =
      ceilTo (bmUniformGrid n : Set ℝ) ∘ bmP n := by
  funext x
  simp [roundMap, (bmUniformGrid n).finite_toSet, bmP]

theorem bmGridLaw_finite (I : Market B S) (hI : I.IsValid) (n : ℕ) :
    ∀ u, IsProbabilityMeasure (bmGridLaw I n u) ∧
      bmGridLaw I n u (↑(bmUniformGrid n) : Set ℝ)ᶜ = 0 := by
  classical
  let G := (bmUniformGrid n : Set ℝ)
  let r := roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => G)
  have m (u : B ⊕ S) : Measurable (r u) := by
    cases u with
    | inl i => simpa only [r,G,bmGridMapB] using (bm_meas_floor (bmUniformGrid n)).comp (bmPm n)
    | inr j => simpa only [r,G,bmGridMapS] using (bm_meas_ceil (bmUniformGrid n)).comp (bmPm n)
  have mr (u : B ⊕ S) (t : ℝ) : r u t ∈ G := by
    have hk := bm_grid_rounding n (bmP n t) (bmPmem n t)
    cases u with
    | inl i => simpa only [r,G,bmGridMapB,Function.comp_apply] using hk.1.1
    | inr j => simpa only [r,G,bmGridMapS,Function.comp_apply] using hk.2.1
  intro u
  let : IsProbabilityMeasure (I.law u) := by cases u with
    | inl i => exact hI.buyerLaw_prob i
    | inr j => exact hI.sellerLaw_prob j
  refine ⟨Measure.isProbabilityMeasure_map (m u).aemeasurable, ?_⟩
  change (I.law u).map (r u) Gᶜ = 0
  rw [Measure.map_apply (m u) (bmUniformGrid n).finite_toSet.measurableSet.compl]
  exact mem_ae_iff.mp (Filter.Eventually.of_forall (mr u))

end BilatMatch
end

section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

def bmGate (B S : Type*) (n : ℕ) : B ⊕ S → Set ℝ :=
  Sum.elim (fun _ => Ici (-bmLevel n)) (fun _ => Iic (bmLevel n))

private theorem gateMem (x : ℝ) : ∀ᶠ n in atTop, x ∈ Icc (-bmLevel n) (bmLevel n) := by
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (|x| : ℝ)
  filter_upwards [hev] with n hn
  unfold bmLevel
  exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩

private theorem atGate (θ : Profile B S) : ∀ᶠ n in atTop, θ ∈ domainProfiles (bmGate B S n) := by
  have hb : ∀ᶠ n in atTop, ∀ i, θ.1 i ∈ Icc (-bmLevel n) (bmLevel n) :=
    eventually_all.mpr fun i => gateMem _
  have hs : ∀ᶠ n in atTop, ∀ j, θ.2 j ∈ Icc (-bmLevel n) (bmLevel n) :=
    eventually_all.mpr fun j => gateMem _
  filter_upwards [hb,hs] with n h h'
  exact ⟨fun i => (h i).1,fun j => (h' j).2⟩

theorem bmGate_meas (n : ℕ) (z : B ⊕ S) : MeasurableSet (bmGate B S n z) := by
  cases z <;> first | exact measurableSet_Ici | exact measurableSet_Iic

private theorem gateMeas (n : ℕ) : MeasurableSet (domainProfiles (bmGate B S n)) := by
  change MeasurableSet ({θ : Profile B S | ∀ i, θ.1 i ∈ bmGate B S n (.inl i)} ∩
    {θ | ∀ j, θ.2 j ∈ bmGate B S n (.inr j)})
  apply MeasurableSet.inter <;> simp only [Set.ofPred_forall] <;> apply MeasurableSet.iInter
  · intro i; exact (bmGate_meas n (.inl i)).preimage ((measurable_pi_apply i).comp measurable_fst)
  · intro j; exact (bmGate_meas n (.inr j)).preimage ((measurable_pi_apply j).comp measurable_snd)

theorem bmGate_eventually_positive (I : Market B S) (hI : I.IsValid) :
    ∀ᶠ n in atTop, ∀ z, I.law z (bmGate B S n z) ≠ 0 := by
  apply eventually_all.mpr
  intro z
  have hmono : Monotone (fun n => bmGate B S n z) := by
    intro a b hab
    cases z with
    | inl i => apply Ici_subset_Ici.mpr; exact neg_le_neg (by unfold bmLevel; exact_mod_cast Nat.succ_le_succ hab)
    | inr j => apply Iic_subset_Iic.mpr; unfold bmLevel; exact_mod_cast Nat.succ_le_succ hab
  have he : (⋃ n, bmGate B S n z) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨n,hn⟩ := (gateMem t).exists
    exact mem_iUnion.mpr ⟨n,by cases z with | inl _ => exact hn.1 | inr _ => exact hn.2⟩
  let : IsProbabilityMeasure (I.law z) := by cases z with
    | inl i => exact hI.buyerLaw_prob i
    | inr j => exact hI.sellerLaw_prob j
  have hp : ∃ n, I.law z (bmGate B S n z) ≠ 0 := by
    by_contra! h
    have hU := measure_iUnion_null h
    rw [he,measure_univ] at hU
    exact one_ne_zero hU
  obtain ⟨N,hN⟩ := hp
  exact (eventually_ge_atTop N).mono fun n hn => (lt_of_lt_of_le (zero_lt_iff.mpr hN) (measure_mono (hmono hn))).ne'

private noncomputable def g b s (n : ℕ) := @roundMap b s (-bmLevel n) (bmLevel n) (fun _ => (bmUniformGrid n : Set ℝ))
private noncomputable def φ (n : ℕ) := @bmMapProfile B S (fun i => g B S n (.inl i)) (fun j => g B S n (.inr j))

private theorem gBuyer (n : ℕ) (i : B) (t : ℝ) : g B S n (.inl i) t =
    floorTo (bmUniformGrid n : Set ℝ) (proj (-bmLevel n) (bmLevel n) t) := by
  simp [g,roundMap,(bmUniformGrid n).finite_toSet]
private theorem gSeller (n : ℕ) (j : S) (t : ℝ) : g B S n (.inr j) t =
    ceilTo (bmUniformGrid n : Set ℝ) (proj (-bmLevel n) (bmLevel n) t) := by
  simp [g,roundMap,(bmUniformGrid n).finite_toSet]

private theorem gm (n : ℕ) (z : B ⊕ S) : Measurable (g B S n z) := by
  have mp : Measurable (proj (-bmLevel n) (bmLevel n)) := by unfold proj; fun_prop
  cases z with
  | inl i => simpa only [show g B S n (.inl i) = _ from funext (gBuyer n i), ← Function.comp_def] using (bm_meas_floor (bmUniformGrid n)).comp mp
  | inr j => simpa only [show g B S n (.inr j) = _ from funext (gSeller n j), ← Function.comp_def] using (bm_meas_ceil (bmUniformGrid n)).comp mp

private theorem gPres (I : Market B S) (hI : I.IsValid) (n : ℕ) :
    MeasurePreserving (φ (B:=B) (S:=S) n) (typeMeasure I) (typeMeasure (I.withLaws (bmGridLaw I n))) :=
  bm_map_preserving I hI (fun i => g B S n (.inl i)) (fun j => g B S n (.inr j))
    (fun i => gm n (.inl i)) (fun j => gm n (.inr j))

private theorem gLim (z : B ⊕ S) (t : ℝ) : Tendsto (fun n => g B S n z t) atTop (𝓝 t) := by
  have hδ : Tendsto (fun n => (1 / bmLevel n : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimL : Tendsto (fun n => t-1/bmLevel n) atTop (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).sub hδ
  have hlimU : Tendsto (fun n => t+1/bmLevel n) atTop (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).add hδ
  cases z with
  | inl i =>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimL tendsto_const_nhds
    · filter_upwards [gateMem t] with n hn
      rw [gBuyer,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      linarith [(bm_grid_rounding n t hn).1.2.2]
    · filter_upwards [gateMem t] with n hn
      rw [gBuyer,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      exact (bm_grid_rounding n t hn).1.2.1
  | inr j =>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimU
    · filter_upwards [gateMem t] with n hn
      rw [gSeller,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      exact (bm_grid_rounding n t hn).2.2.1
    · filter_upwards [gateMem t] with n hn
      rw [gSeller,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      linarith [(bm_grid_rounding n t hn).2.2.2]

private noncomputable def gateScore (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem scoreMeas (I : Market B S) : Measurable (gateScore I) := by
  classical
  refine Measurable.iSup fun M => Measurable.iSup fun _ => Measurable.tsum fun e : M => ?_
  exact (((measurable_pi_apply e.val.1).comp measurable_fst).sub
    ((measurable_pi_apply e.val.2).comp measurable_snd)).ennreal_ofReal

private theorem gClip (n : ℕ) (x : ℝ) : proj (-bmLevel n) (bmLevel n) x ∈ Icc (-bmLevel n) (bmLevel n) := by
  have h0 : 0 ≤ bmLevel n := by unfold bmLevel; positivity
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem clipped_le_pos (l u v c : ℝ) (hl : l ≤ u) :
    ENNReal.ofReal (proj l u v - proj l u c) ≤ ENNReal.ofReal (v-c) := by
  by_cases hv : v ≤ l
  · have he : proj l u v = l := max_eq_left ((min_le_right _ _).trans hv)
    rw [he,proj,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]; exact zero_le
  by_cases hc : u ≤ c
  · have he : proj l u c = u := by simp [proj,min_eq_left hc,max_eq_right hl]
    rw [he,proj,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (max_le hl (min_le_left _ _)))]; exact zero_le
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_sub (max_le (le_of_not_ge hv) (min_le_right _ _))
    (by unfold proj; rw [min_eq_right (le_of_not_ge hc)]; exact le_max_right _ _)

private theorem gateScore_le (I : Market B S) (n : ℕ) (θ : Profile B S) : gateScore I (φ n θ) ≤ gateScore I θ := by
  refine iSup_mono fun M => iSup_mono fun _ => ENNReal.tsum_le_tsum fun e : M => ?_
  change ENNReal.ofReal (g B S n (.inl e.val.1) (θ.1 _) - g B S n (.inr e.val.2) (θ.2 _)) ≤ _
  rw [gBuyer, gSeller]
  apply le_trans _ (clipped_le_pos (-bmLevel n) (bmLevel n) _ _ (by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  exact ENNReal.ofReal_le_ofReal (sub_le_sub
    (bm_grid_rounding n _ (gClip n (θ.1 e.val.1))).1.2.1 (bm_grid_rounding n _ (gClip n (θ.2 e.val.2))).2.2.1)

private theorem scoreLimit (I : Market B S) (θ : Profile B S) :
    Tendsto (fun n => gateScore I (φ n θ)) atTop (𝓝 (gateScore I θ)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨M,hm⟩ := lt_iSup_iff.mp ha
    obtain ⟨hM,hv⟩ := lt_iSup_iff.mp hm
    have hc : Tendsto (fun n => ∑' e : M, ENNReal.ofReal ((φ n θ).1 e.val.1 - (φ n θ).2 e.val.2)) atTop
        (𝓝 (∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2))) := by
      simp only [tsum_fintype]
      exact tendsto_finsetSum _ (fun e _ => ENNReal.tendsto_ofReal
          ((gLim (Sum.inl e.val.1 : B ⊕ S) _).sub (gLim (Sum.inr e.val.2 : B ⊕ S) _)))
    exact (hc.eventually (Ioi_mem_nhds hv)).mono fun n h =>
      h.trans_le (le_iSup₂_of_le M hM le_rfl)
  · intro b hb; exact Eventually.of_forall fun n => (gateScore_le I n θ).trans_lt hb


/-- Gating plus common projection and mesh refinement recovers the unrestricted first best.
The conditional markets and their rounded versions have finite benchmarks whenever the
conditioning event has positive chance. -/
theorem bmGate_grid_converges (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤) :
    let E := bmGate B S
    let K := fun n => bm6_condMarket I (E n)
    let J := fun n => (K n).withLaws (bmGridLaw (K n) n)
    (∀ᶠ n in atTop, (∀ z, I.law z (E n z) ≠ 0) ∧ FB (J n) < ⊤) ∧
    Tendsto (fun n => (bm6_activeMass I (E n)).toReal * (FB (J n)).toReal) atTop (𝓝 (FB I).toReal) := by
  classical
  let E := bmGate B S
  let K := fun n => bm6_condMarket I (E n)
  let J := fun n => (K n).withLaws (bmGridLaw (K n) n)
  let W := fun n => (domainProfiles (E n)).indicator (fun θ => gateScore I (φ n θ))
  have hm (n : ℕ) : Measurable (W n) :=
    ((scoreMeas I).comp (gPres I hI n).measurable).indicator (gateMeas n)
  have hle (n : ℕ) (θ : Profile B S) : W n θ ≤ gateScore I θ := by
    by_cases h : θ ∈ domainProfiles (E n)
    · simpa [W,h] using gateScore_le I n θ
    · simp [W,h]
  have hlim (θ : Profile B S) : Tendsto (fun n => W n θ) atTop (𝓝 (gateScore I θ)) :=
    (scoreLimit I θ).congr' ((atGate θ).mono fun n hn =>
      (indicator_of_mem (show θ ∈ domainProfiles (E n) from hn) _).symm)
  have hpi := tendsto_lintegral_of_dominated_convergence (μ:=typeMeasure I) (gateScore I) hm
    (fun n => Eventually.of_forall (hle n)) hfin.ne (Eventually.of_forall hlim)
  have heq (n : ℕ) (hn : ∀ z, I.law z (E n z) ≠ 0) :
      (∫⁻ θ, W n θ ∂typeMeasure I) = bm6_activeMass I (E n) * FB (J n) := by
    rw [show (∫⁻ θ, W n θ ∂typeMeasure I) = ∫⁻ θ in domainProfiles (E n), gateScore I (φ n θ) ∂typeMeasure I from
      lintegral_indicator (gateMeas n) _]
    rw [bm6_cond_profile I hI (E n) hn,lintegral_smul_measure,smul_eq_mul]
    congr 1
    exact (gPres (K n) (bm6_cond_valid I hI (E n) hn) n).lintegral_comp (scoreMeas I)
  have hlim' : Tendsto (fun n => bm6_activeMass I (E n) * FB (J n)) atTop (𝓝 (FB I)) :=
    hpi.congr' ((bmGate_eventually_positive I hI).mono (fun n h => heq n h))
  refine ⟨?_,?_⟩
  · filter_upwards [bmGate_eventually_positive I hI] with n hn
    refine ⟨hn,?_⟩
    have hprod : bm6_activeMass I (E n) ≠ 0 := by
      unfold bm6_activeMass
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hn (.inl i)))
        (Finset.prod_ne_zero_iff.mpr (fun j _ => hn (.inr j)))
    have hfin' : bm6_activeMass I (E n) * FB (J n) < ⊤ := (heq n hn) ▸ ((lintegral_mono (hle n)).trans_lt hfin)
    by_contra! hj
    rw [top_le_iff.mp hj,ENNReal.mul_top hprod] at hfin'
    exact hfin'.false
  · simpa only [Function.comp_def,ENNReal.toReal_mul] using (ENNReal.tendsto_toReal hfin.ne).comp hlim'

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

end ReportTranslation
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

def bm4Domain (l u : ℝ) (d : Set ℝ) := (d.Finite ∧ l ∈ d ∧ u ∈ d ∧ d ⊆ Icc l u) ∨ d = Icc l u

theorem b4end {l u : ℝ} (hlu : l ≤ u) {d : Set ℝ} (hd : bm4Domain l u d) :
    l ∈ d ∧ u ∈ d ∧ d ⊆ Icc l u := by
  rcases hd with h|rfl
  · exact h.2
  · exact ⟨left_mem_Icc.mpr hlu,right_mem_Icc.mpr hlu,Subset.rfl⟩

theorem b4ClipMem (l u : ℝ) (hlu : l ≤ u) (t : ℝ) : proj l u t ∈ Icc l u :=
  ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩

theorem b4BuyerRound {B S : Type*} (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (i : B) :
    Measurable (roundMap l u D (.inl i)) ∧ ∀ t,
      roundMap l u D (.inl i) t ∈ D (.inl i) ∧ roundMap l u D (.inl i) t ≤ proj l u t := by
  classical
  have he := b4end hlu (hD (.inl i))
  have hm : Measurable (proj l u) := by unfold proj; fun_prop
  by_cases hf : (D (.inl i)).Finite
  · let G := hf.toFinset
    have hd : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
    have heq : roundMap l u D (.inl i) = floorTo (G : Set ℝ) ∘ proj l u := by
      funext t; simp only [roundMap,hd,if_pos G.finite_toSet,Function.comp_apply]
    rw [heq]
    refine ⟨(bm_meas_floor G).comp hm, ?_⟩
    intro t
    have hx : ∃ g ∈ G, g ≤ proj l u t := ⟨l,hf.mem_toFinset.mpr he.1,(b4ClipMem l u hlu t).1⟩
    exact ⟨hf.mem_toFinset.mp (bm_floor_grid G _ hx), bm_floor_le G _ hx⟩
  · have hd := (hD (.inl i)).resolve_left fun h => hf h.1
    have heq : roundMap l u D (.inl i) = proj l u := by
      funext t; simp only [roundMap,if_neg hf]
    rw [heq,hd]
    exact ⟨hm,fun t => ⟨b4ClipMem l u hlu t,le_rfl⟩⟩

theorem b4SellerRound {B S : Type*} (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (j : S) :
    Measurable (roundMap l u D (.inr j)) ∧ ∀ t,
      roundMap l u D (.inr j) t ∈ D (.inr j) ∧ proj l u t ≤ roundMap l u D (.inr j) t := by
  classical
  have he := b4end hlu (hD (.inr j))
  have hm : Measurable (proj l u) := by unfold proj; fun_prop
  by_cases hf : (D (.inr j)).Finite
  · let G := hf.toFinset
    have hd : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
    have heq : roundMap l u D (.inr j) = ceilTo (G : Set ℝ) ∘ proj l u := by
      funext t; simp only [roundMap,hd,if_pos G.finite_toSet,Function.comp_apply]
    rw [heq]
    refine ⟨(bm_meas_ceil G).comp hm,?_⟩
    intro t
    let F := G.filter (proj l u t ≤ ·)
    have hn : F.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr he.2.1,(b4ClipMem l u hlu t).2⟩⟩
    have hmin := Finset.mem_filter.mp (F.min'_mem hn)
    have heq : ceilTo (G : Set ℝ) (proj l u t) = F.min' hn :=
      IsLeast.csInf_eq ⟨hmin,fun z hz => F.min'_le z (Finset.mem_filter.mpr hz)⟩
    change ceilTo (G : Set ℝ) (proj l u t) ∈ D (.inr j) ∧ proj l u t ≤ ceilTo (G : Set ℝ) (proj l u t)
    rw [heq]
    exact ⟨hf.mem_toFinset.mp hmin.1,hmin.2⟩
  · have hd := (hD (.inr j)).resolve_left fun h => hf h.1
    have heq : roundMap l u D (.inr j) = proj l u := by
      funext t; simp only [roundMap,if_neg hf]
    rw [heq,hd]
    exact ⟨hm,fun t => ⟨b4ClipMem l u hlu t,le_rfl⟩⟩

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
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

private theorem b4_buyer_end {l u : ℝ} {d : Set ℝ} (hlu : l ≤ u) (hd : bm4Domain l u d) (q : ℝ → ℝ) :
    buyerEnvelopePay d q l = l * q l := by
  classical
  unfold buyerEnvelopePay buyerRent
  by_cases hf : d.Finite
  · have he : {x : ℝ | x ∈ d ∧ x < l} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge ((b4end hlu hd).2.2 h.1).1)
    simp [hf,he]
  · have he := hd.resolve_left fun h => hf h.1
    rw [if_neg hf,he]
    simp only [csInf_Icc hlu,intervalIntegral.integral_same,sub_zero]

private theorem b4_seller_end {l u : ℝ} {d : Set ℝ} (hlu : l ≤ u) (hd : bm4Domain l u d) (q : ℝ → ℝ) :
    sellerEnvelopePay d q u = -(u * q u) := by
  classical
  unfold sellerEnvelopePay sellerRent
  by_cases hf : d.Finite
  · have he : {x : ℝ | x ∈ d ∧ u < x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge ((b4end hlu hd).2.2 h.1).2)
    simp [hf,he]
  · have he := hd.resolve_left fun h => hf h.1
    rw [if_neg hf,he]
    simp only [csSup_Icc hlu,intervalIntegral.integral_same,sub_zero]

theorem b4BuyerValid (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hJ : J.IsValid) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : B) (t : ℝ) :
    (l ≤ t → 0 ≤ A.utilB i t (roundMap l u D (.inl i) t) ∧
      ∀ r ∈ D (.inl i), A.utilB i t r ≤ A.utilB i t (roundMap l u D (.inl i) t)) ∧
    (t < l → (∀ r ∈ D (.inl i), A.utilB i t r ≤ 0) ∧
      (roundMap l u D (.inl i) t = l) ∧
      A.utilB i t l = (t-l) * A.interimXB i l) := by
  classical
  let d := D (.inl i)
  have h := b4end hlu (hD (.inl i))
  constructor
  · intro ht
    by_cases hf : d.Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have htG : ∃ g ∈ G, g ≤ t := ⟨l,hf.mem_toFinset.mpr h.1,ht⟩
      have hh := (bm_buyer_response hJ D hdom A henv hic hir i G he t).1 htG
      have hfl : floorTo (G : Set ℝ) t = roundMap l u D (.inl i) t := by
        simp only [roundMap,he,if_pos G.finite_toSet]
        unfold floorTo
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨hxG,hxt⟩
          exact ⟨hxG,le_trans (le_min ((h.2.2 (hf.mem_toFinset.mp hxG)).2) hxt) (le_max_right _ _)⟩
        · rintro ⟨hxG,hxp⟩
          exact ⟨hxG,hxp.trans (max_le ht (min_le_right _ _))⟩
      rw [← hfl,he]
      exact hh
    · have he := (hD (.inl i)).resolve_left (fun h => hf h.1)
      rw [show roundMap l u D (.inl i) t = proj l u t by unfold roundMap; exact if_neg hf]
      by_cases hu : t ≤ u
      · rw [show proj l u t = t by simp [proj,min_eq_right hu,max_eq_right ht]]
        have hd : t ∈ D (.inl i) := he ▸ (show t ∈ Icc l u from ⟨ht,hu⟩)
        exact ⟨hir.1 i t hd,hic.1 i t hd⟩
      · have hut := le_of_not_ge hu
        rw [show proj l u t = u by simp [proj,min_eq_left hut,max_eq_right hlu]]
        have hh := hir.1 i u h.2.1
        constructor
        · unfold Mechanism.utilB at *
          nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hut) (bm_interimXB_nonneg A i u)]
        · intro r hr
          have hic' := hic.1 i u h.2.1 r hr
          have hm := bm_ic_monoB A D hic i hr h.2.1 (h.2.2 hr).2
          unfold Mechanism.utilB at *
          nlinarith only [hic',mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hm)]
  · intro ht
    have he : proj l u t = l := max_eq_left ((min_le_right _ _).trans ht.le)
    obtain ⟨hm,hs⟩ := (b4BuyerRound l u hlu D hD i).2 t
    have hrl : roundMap l u D (.inl i) t = l := le_antisymm (hs.trans_eq he) (h.2.2 hm).1
    have hp := (bm_intpayB hJ D hdom A henv i l h.1).trans (b4_buyer_end hlu (hD (.inl i)) _)
    refine ⟨?_,hrl,by unfold Mechanism.utilB; rw [hp]; ring⟩
    intro r hr
    have hl := hic.1 i l h.1 r hr
    unfold Mechanism.utilB at *
    rw [hp] at hl
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr ht.le) (bm_interimXB_nonneg A i r)]

theorem b4SellerValid (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hJ : J.IsValid) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (j : S) (t : ℝ) :
    (t ≤ u → 0 ≤ A.utilS j t (roundMap l u D (.inr j) t) ∧
      ∀ r ∈ D (.inr j), A.utilS j t r ≤ A.utilS j t (roundMap l u D (.inr j) t)) ∧
    (u < t → (∀ r ∈ D (.inr j), A.utilS j t r ≤ 0) ∧
      (roundMap l u D (.inr j) t = u) ∧
      A.utilS j t u = (u-t) * A.interimXS j u) := by
  classical
  let d := D (.inr j)
  have h := b4end hlu (hD (.inr j))
  constructor
  · intro ht
    by_cases hf : d.Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have htG : ∃ g ∈ G, t ≤ g := ⟨u,hf.mem_toFinset.mpr h.2.1,ht⟩
      have hh := (bm_seller_response hJ D hdom A henv hic hir j G he t).1 htG
      have hfl : ceilTo (G : Set ℝ) t = roundMap l u D (.inr j) t := by
        simp only [roundMap,he,if_pos G.finite_toSet]
        unfold ceilTo
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨hxG,hxt⟩
          exact ⟨hxG,max_le ((h.2.2 (hf.mem_toFinset.mp hxG)).1) ((min_le_right _ _).trans hxt)⟩
        · rintro ⟨hxG,hxp⟩
          exact ⟨hxG,(le_trans (le_min ht le_rfl) (le_max_right _ _)).trans hxp⟩
      rw [← hfl,he]
      exact hh
    · have he := (hD (.inr j)).resolve_left (fun h => hf h.1)
      rw [show roundMap l u D (.inr j) t = proj l u t by unfold roundMap; exact if_neg hf]
      by_cases hl : l ≤ t
      · rw [show proj l u t = t by simp [proj,min_eq_right ht,max_eq_right hl]]
        have hd : t ∈ D (.inr j) := he ▸ (show t ∈ Icc l u from ⟨hl,ht⟩)
        exact ⟨hir.2 j t hd,hic.2 j t hd⟩
      · have htl := le_of_not_ge hl
        rw [show proj l u t = l by simp [proj,min_eq_right ht,max_eq_left htl]]
        have hh := hir.2 j l h.1
        constructor
        · unfold Mechanism.utilS at *
          nlinarith only [hh,mul_nonneg (sub_nonneg.mpr htl) (bm_interimXS_nonneg A j l)]
        · intro r hr
          have hic' := hic.2 j l h.1 r hr
          have hm := bm_ic_antiS A D hic j h.1 hr (h.2.2 hr).1
          unfold Mechanism.utilS at *
          nlinarith only [hic',mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr hm)]
  · intro ht
    have he : proj l u t = u := by simp [proj,min_eq_left ht.le,max_eq_right hlu]
    obtain ⟨hm,hs⟩ := (b4SellerRound l u hlu D hD j).2 t
    rw [he] at hs
    have hru : roundMap l u D (.inr j) t = u := le_antisymm (h.2.2 hm).2 hs
    have hp := (bm_intpayS hJ D hdom A henv j u h.2.1).trans (b4_seller_end hlu (hD (.inr j)) _)
    refine ⟨?_,hru,by unfold Mechanism.utilS; rw [hp]; ring⟩
    intro r hr
    have hl := hic.2 j u h.2.1 r hr
    unfold Mechanism.utilS at *
    rw [hp] at hl
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr ht.le) (bm_interimXS_nonneg A j r)]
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

end BilatMatch.ReportTranslation
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

/-- Off-support reports opt out as a profile only in the bounded-prior construction. -/
noncomputable def b4T (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) : ReportTranslation B S where
  f := fun i => roundMap l u D (.inl i)
  g := fun j => roundMap l u D (.inr j)
  mf := fun i => (b4BuyerRound l u hlu D hD i).1
  mg := fun j => (b4SellerRound l u hlu D hD j).1
  P := fun _ => {t | full = true ∨ l ≤ t}
  Q := fun _ => {t | full = true ∨ t ≤ u}
  mP := fun _ => by cases full <;> simp; exact measurableSet_setOfPred.mp measurableSet_Ici
  mQ := fun _ => by cases full <;> simp; exact measurableSet_setOfPred.mp measurableSet_Iic

private theorem b4MenuOpt (m : ℝ → ℝ) (d : Set ℝ) (U : ℝ → ℝ → ℝ)
    (good active : ℝ → Prop) [DecidablePred active]
    (hd : ∀ r, m r ∈ d) (hg : ∀ t, good t → active t)
    (hw : ∀ t, good t → 0 ≤ U t (m t) ∧ ∀ z ∈ d, U t z ≤ U t (m t))
    (hl : ∀ t, ¬good t → ∀ z ∈ d, U t z ≤ 0)
    (hz : ∀ t, ¬good t → active t → U t (m t) = 0) :
    (∀ t r, (if active r then U t (m r) else 0) ≤ (if active t then U t (m t) else 0)) ∧
    ∀ t, 0 ≤ (if active t then U t (m t) else 0) := by
  constructor
  · intro t r
    by_cases h : good t
    · rw [if_pos (hg t h)]
      split_ifs with hr
      · exact (hw t h).2 _ (hd r)
      · exact (hw t h).1
    · have he : (if active t then U t (m t) else 0) = 0 := by split_ifs with hh; exact hz t h hh; rfl
      rw [he]
      split_ifs
      · exact hl t h _ (hd r)
      · rfl
  · intro t
    by_cases h : good t
    · rw [if_pos (hg t h)]; exact (hw t h).1
    · split_ifs with hh
      · rw [hz t h hh]
      · rfl

private theorem b4_xB_low (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (hpos : A.PosSurplusOn (domainProfiles D)) (i : B) : A.interimXB i l = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  have hu : updateBuyer θ i l ∈ domainProfiles D := by
    refine ⟨?_,hθ.2⟩
    intro k; by_cases hk : k=i
    · subst k; simpa [updateBuyer] using (b4end hlu (hD (.inl i))).1
    · simpa [updateBuyer,Function.update_of_ne hk] using hθ.1 k
  have hz (j : S) : A.x (i,j) (updateBuyer θ i l) = 0 := by
    have he : {ω | (i,j) ∈ A.alloc (updateBuyer θ i l) ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have gp := hpos _ hu ω _ hω
      have hj := ((b4end hlu (hD (.inr j))).2.2 (hθ.2 j)).1
      simpa [updateBuyer, not_lt_of_ge hj] using gp
    simp [Mechanism.x,he]
  simp only [Mechanism.xB,hz,tsum_zero,Pi.zero_apply]

private theorem b4_xS_high (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (hpos : A.PosSurplusOn (domainProfiles D)) (j : S) : A.interimXS j u = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  have hu : updateSeller θ j u ∈ domainProfiles D := by
    refine ⟨hθ.1,?_⟩
    intro k; by_cases hk : k=j
    · subst k; simpa [updateSeller] using (b4end hlu (hD (.inr j))).2.1
    · simpa [updateSeller,Function.update_of_ne hk] using hθ.2 k
  have hz (i : B) : A.x (i,j) (updateSeller θ j u) = 0 := by
    have he : {ω | (i,j) ∈ A.alloc (updateSeller θ j u) ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have gp := hpos _ hu ω _ hω
      have hi := ((b4end hlu (hD (.inl i))).2.2 (hθ.1 i)).2
      simpa [updateSeller, not_lt_of_ge hi] using gp
    simp [Mechanism.x,he]
  simp only [Mechanism.xS,hz,tsum_zero,Pi.zero_apply]

theorem b4LiftIC (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) (hI : I.IsValid) (hJ : J.IsValid)
    (hF : J.family = I.family) (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (hpos : full = true → A.PosSurplusOn (domainProfiles D))
    (hp : MeasurePreserving (bmMapProfile (b4T l u hlu D hD full).f (b4T l u hlu D hD full).g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ (b4T l u hlu D hD full).active) :
    let A' := (b4T l u hlu D hD full).lift I J hI hF A
    A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) := by
  classical
  let T := b4T l u hlu D hD full
  have hb (i : B) := b4MenuOpt (T.f i) (D (.inl i)) (A.utilB i) (fun t => l ≤ t) (fun t => t ∈ T.P i)
    (fun r => ((b4BuyerRound l u hlu D hD i).2 r).1) (fun _ h => Or.inr h)
    (fun t => (b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).1)
    (fun t h => ((b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).2 (lt_of_not_ge h)).1)
    (fun t h ha => by
      obtain ⟨_,hr,hu⟩ := (b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).2 (lt_of_not_ge h)
      change A.utilB i t (roundMap l u D (.inl i) t) = 0
      rw [hr,hu,b4_xB_low l u hlu D hD hdom A (hpos (ha.resolve_right h)) i,mul_zero])
  have hs (j : S) := b4MenuOpt (T.g j) (D (.inr j)) (A.utilS j) (fun t => t ≤ u) (fun t => t ∈ T.Q j)
    (fun r => ((b4SellerRound l u hlu D hD j).2 r).1) (fun _ h => Or.inr h)
    (fun t => (b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).1)
    (fun t h => ((b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).2 (lt_of_not_ge h)).1)
    (fun t h ha => by
      obtain ⟨_,hr,hu⟩ := (b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).2 (lt_of_not_ge h)
      change A.utilS j t (roundMap l u D (.inr j) t) = 0
      rw [hr,hu,b4_xS_high l u hlu D hD hdom A (hpos (ha.resolve_right h)) j,mul_zero])
  change (T.lift I J hI hF A).IsBICOn _ ∧ (T.lift I J hI hF A).IsIIROn _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i t _ r _; simpa only [T.utilB_eq hI hF A hp hact] using (hb i).1 t r
  · intro j t _ r _; simpa only [T.utilS_eq hI hF A hp hact] using (hs j).1 t r
  · intro i t _; simpa only [T.utilB_eq hI hF A hp hact] using (hb i).2 t
  · intro j t _; simpa only [T.utilS_eq hI hF A hp hact] using (hs j).2 t

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

theorem b4Interim (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) (D : B ⊕ S → Set ℝ) (henv : A.IsNormalizedEnvelope D)
    (hmap : ∀ θ, bmMapProfile T.f T.g θ ∈ domainProfiles D) :
    (T.lift I J hI hF A).InterimIntegrable := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  constructor
  · intro i r
    let c := buyerEnvelopePay (D (.inl i)) (A.interimXB i) (T.f i r)
    let E := (fun θ : Profile B S => updateBuyer θ i r) ⁻¹' T.active
    have hm : MeasurableSet E := T.active_meas.preimage (bm_meas_updateB i r)
    apply ((integrable_const (μ := typeMeasure I) c).indicator hm).congr
    apply Filter.Eventually.of_forall
    intro θ
    change E.indicator (fun _ => c) θ = (T.lift I J hI hF A).pay (updateBuyer θ i r) (.inl i)
    by_cases ht : updateBuyer θ i r ∈ T.active
    · have hP := (henv _ (hmap (updateBuyer θ i r))).1 i
      rw [T.pay_eq hI hF A,if_pos ht,Set.indicator_of_mem (show θ ∈ E from ht),hP]
      simp [bmMapProfile,updateBuyer,c]
    · rw [T.pay_eq hI hF A,if_neg ht,Set.indicator_of_notMem (show θ ∉ E from ht)]
  · intro j r
    let c := sellerEnvelopePay (D (.inr j)) (A.interimXS j) (T.g j r)
    let E := (fun θ : Profile B S => updateSeller θ j r) ⁻¹' T.active
    have hm : MeasurableSet E := T.active_meas.preimage (bm_meas_updateS j r)
    apply ((integrable_const (μ := typeMeasure I) c).indicator hm).congr
    apply Filter.Eventually.of_forall
    intro θ
    change E.indicator (fun _ => c) θ = (T.lift I J hI hF A).pay (updateSeller θ j r) (.inr j)
    by_cases ht : updateSeller θ j r ∈ T.active
    · have hP := (henv _ (hmap (updateSeller θ j r))).2 j
      rw [T.pay_eq hI hF A,if_pos ht,Set.indicator_of_mem (show θ ∈ E from ht),hP]
      simp [bmMapProfile,updateSeller,c]
    · rw [T.pay_eq hI hF A,if_neg ht,Set.indicator_of_notMem (show θ ∉ E from ht)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem b4_validJ (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ)
    (hG : ∀ z, IsProbabilityMeasure (G z)) : (I.withLaws G).IsValid :=
  ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,
   fun i => hG (.inl i),fun j => hG (.inr j)⟩

theorem b4_domainJ (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ)
    (hG : ∀ z, IsProbabilityMeasure (G z)) (D : B ⊕ S → Set ℝ) (hGD : ∀ z, G z (D z)ᶜ = 0) :
    ∀ᵐ θ ∂typeMeasure (I.withLaws G), θ ∈ domainProfiles D := by
  apply bmDomain_ae _ (b4_validJ I hI G hG)
  rintro (i|j)
  · exact mem_ae_iff.mpr (hGD (.inl i))
  · exact mem_ae_iff.mpr (hGD (.inr j))

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm6_mass_pos (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ z, I.law z (E z) ≠ 0) : 0 < (bm6_activeMass I E).toReal := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  unfold bm6_activeMass
  apply ENNReal.toReal_pos
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hp (.inl i)))
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hp (.inr j)))
  · exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)
      (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)

theorem bm6_scale_sup (I J : Market B S) (α v p : ℝ) (hp : 0 < p)
    (h : (v : EReal) ≤ Valpha J α)
    (hmove : ∀ A : Mechanism J, A.Admissible → A.IsBICOn (wholeLine B S) → A.IsIIROn (wholeLine B S) →
      ((p*(A.GFT + α*A.Rev) : ℝ) : EReal) ≤ Valpha I α) :
    ((p*v : ℝ) : EReal) ≤ Valpha I α := by
  by_contra! hn
  obtain ⟨w,hw,hwv⟩ := EReal.exists_between_coe_real hn
  have hwv' : w/p < v := (div_lt_iff₀ hp).mpr ((mul_comm v p) ▸ (EReal.coe_lt_coe_iff.mp hwv))
  have hx : (((w/p : ℝ) : EReal)) < Valpha J α := (EReal.coe_lt_coe_iff.mpr hwv').trans_le h
  unfold Valpha ValphaOn at hx
  obtain ⟨A,hA⟩ := lt_iSup_iff.mp hx
  obtain ⟨hprop,hs⟩ := lt_iSup_iff.mp hA
  have hgt := (div_lt_iff₀ hp).mp (EReal.coe_lt_coe_iff.mp hs)
  have hbad := hmove A hprop.1 hprop.2.1 hprop.2.2
  rw [mul_comm p] at hbad
  exact (not_lt_of_ge hbad) (hw.trans (EReal.coe_lt_coe_iff.mpr hgt))

noncomputable def bm6T (B S : Type*) (n : ℕ) : ReportTranslation B S :=
  b4T (-bmLevel n) (bmLevel n) (by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n])
    (fun _ => (bmUniformGrid n : Set ℝ))
    (fun _ => Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩) false

theorem bm6T_active (n : ℕ) : (bm6T B S n).active = domainProfiles (bmGate B S n) := by
  ext θ
  change ((∀ i : B, false = true ∨ -bmLevel n ≤ θ.1 i) ∧ (∀ j : S, false = true ∨ θ.2 j ≤ bmLevel n)) ↔ _
  change _ ↔ ((∀ i : B, -bmLevel n ≤ θ.1 i) ∧ (∀ j : S, θ.2 j ≤ bmLevel n))
  simp

theorem bm6T_mem (n : ℕ) (θ : Profile B S) :
    bmMapProfile (bm6T B S n).f (bm6T B S n).g θ ∈ domainProfiles (fun _ => (bmUniformGrid n : Set ℝ)) := by
  have hl : -bmLevel n ≤ bmLevel n := by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let D := fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)
  have hd u : bm4Domain (-bmLevel n) (bmLevel n) (D u) := Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩
  exact ⟨fun i => ((b4BuyerRound _ _ hl D hd i).2 _).1, fun j => ((b4SellerRound _ _ hl D hd j).2 _).1⟩

theorem bm6T_favorable (n : ℕ) (θ : Profile B S) (hθ : θ ∈ (bm6T B S n).active) :
    (∀ i, (bm6T B S n).f i (θ.1 i) ≤ θ.1 i) ∧ (∀ j, θ.2 j ≤ (bm6T B S n).g j (θ.2 j)) := by
  have hl : -bmLevel n ≤ bmLevel n := by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let D := fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)
  have hd z : bm4Domain (-bmLevel n) (bmLevel n) (D z) := Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩
  rw [bm6T_active] at hθ
  constructor
  · intro i
    apply ((b4BuyerRound _ _ hl D hd i).2 _).2.trans
    exact max_le (hθ.1 i) (min_le_right _ _)
  · intro j
    apply le_trans _ ((b4SellerRound _ _ hl D hd j).2 _).2
    exact (le_min (hθ.2 j) le_rfl).trans (le_max_right _ _)

theorem bm6_cond_active (I : Market B S) (hI : I.IsValid) (n : ℕ)
    (hp : ∀ z, I.law z (bmGate B S n z) ≠ 0) :
    ∀ᵐ θ ∂typeMeasure (bm6_condMarket I (bmGate B S n)), θ ∈ (bm6T B S n).active := by
  let E := bmGate B S n
  let K := bm6_condMarket I E
  have hk := bm6_cond_valid I hI E hp
  let G (u) := ProbabilityTheory.cond (I.law u) (E u)
  have hprob : ∀ u, IsProbabilityMeasure (G u) := fun u => by cases u with
    | inl i => exact hk.buyerLaw_prob i
    | inr j => exact hk.sellerLaw_prob j
  rw [bm6T_active]
  apply b4_domainJ I hI G hprob E
  intro u
  simp [G,ProbabilityTheory.cond, Measure.smul_apply,Measure.restrict_apply (bmGate_meas n u).compl,E]

theorem bm6T_map (K : Market B S) (hK : K.IsValid) (n : ℕ) :
    MeasurePreserving (bmMapProfile (bm6T B S n).f (bm6T B S n).g)
      (typeMeasure K) (typeMeasure (K.withLaws (bmGridLaw K n))) :=
  bm_map_preserving K hK _ _ (bm6T B S n).mf (bm6T B S n).mg

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

private noncomputable def gaScore (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem gaEdgeMeas (A : Mechanism I) (e : B × S) :
    Measurable (fun θ : Profile B S => (θ.1 e.1 - θ.2 e.2) * A.x e θ) :=
  (((measurable_pi_apply e.1).comp measurable_fst).sub
    ((measurable_pi_apply e.2).comp measurable_snd)).mul
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

private theorem gaInt (A : Mechanism I)
    (h : (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ| ∂typeMeasure I) < ⊤) :
    Integrable A.gftIntegrand (typeMeasure I) := by
  classical
  unfold Mechanism.gftIntegrand
  simp_rw [tsum_fintype]
  apply integrable_finsetSum
  intro e _
  refine ⟨(gaEdgeMeas A e).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using lt_of_le_of_lt (lintegral_mono
    (fun θ => ENNReal.le_tsum (f := fun e : I.edges => ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ|) e)) h

private theorem gaGains (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (M : Mechanism I) (C : ℝ) (low : ∀ θ e, (∃ ω, e ∈ M.alloc θ ω) → θ.2 e.2 - θ.1 e.1 ≤ C) :
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * M.x e θ| ∂typeMeasure I) < ⊤ := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have he (θ : Profile B S) (e : I.edges) :
      ENNReal.ofReal |(θ.1 e.val.1-θ.2 e.val.2)*M.x e θ| ≤ gaScore I θ + ENNReal.ofReal C := by
    by_cases hx : ∃ ω, e.val ∈ M.alloc θ ω
    · obtain ⟨ω,hw⟩ := hx
      have hx1 : M.x e θ ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      apply (ENNReal.ofReal_le_ofReal (show |(θ.1 e.val.1-θ.2 e.val.2)*M.x e θ| ≤ |θ.1 e.val.1-θ.2 e.val.2| by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ M.x e θ from ENNReal.toReal_nonneg)]
        exact mul_le_of_le_one_right (abs_nonneg _) hx1)).trans
      by_cases hz : 0 ≤ θ.1 e.val.1-θ.2 e.val.2
      · rw [abs_of_nonneg hz]
        apply le_trans _ (le_add_of_nonneg_right (zero_le : 0 ≤ ENNReal.ofReal C))
        apply le_trans _ (le_iSup₂_of_le (M.alloc θ ω) (M.alloc_mem θ ω) le_rfl)
        exact ENNReal.le_tsum (f := fun x : M.alloc θ ω => ENNReal.ofReal (θ.1 x.val.1 - θ.2 x.val.2)) ⟨e.val,hw⟩
      · rw [abs_of_neg (lt_of_not_ge hz),neg_sub]
        exact (ENNReal.ofReal_le_ofReal (low θ e ⟨ω,hw⟩)).trans (le_add_of_nonneg_left zero_le)
    · have hempty : {ω | e.val ∈ M.alloc θ ω} = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun ω hω => hx ⟨ω,hω⟩)
      simp [Mechanism.x,hempty]
  simp_rw [tsum_fintype]
  rw [lintegral_finsetSum]
  · apply ENNReal.sum_lt_top.mpr
    intro e _
    apply (lintegral_mono (fun θ => he θ e)).trans_lt
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hfin,ENNReal.ofReal_lt_top⟩
  · intro e _; exact (gaEdgeMeas M e).abs.ennreal_ofReal

private theorem gate_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ρ : Measure Y} {E : Set X} {φ : X → Y} {p : ENNReal}
    (hE : MeasurableSet E) (hm : μ.restrict E = p • ν) (hp : MeasurePreserving φ ν ρ)
    (f : Y → ℝ) (hf : Measurable f) :
    (∫ x, E.indicator (f ∘ φ) x ∂μ) = p.toReal * ∫ y, f y ∂ρ := by
  rw [integral_indicator hE,hm,integral_smul_measure,smul_eq_mul, ← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem bm6_gated_accounting (I J : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (E : B ⊕ S → Set ℝ) (hpos : ∀ z, I.law z (E z) ≠ 0) (T : ReportTranslation B S)
    (hTE : T.active = domainProfiles E) (hF : J.family = I.family) (hE : J.edges = I.edges)
    (R : Mechanism J) (hR : R.Admissible)
    (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure (bm6_condMarket I E)) (typeMeasure J))
    (C : ℝ) (hlow : ∀ θ ∈ T.active, ∀ i j, θ.2 j - θ.1 i ≤ C)
    (hdom : ∀ θ ∈ T.active, (∀ i, T.f i (θ.1 i) ≤ θ.1 i) ∧ ∀ j, θ.2 j ≤ T.g j (θ.2 j))
    (hint : (T.lift I J hI hF R).InterimIntegrable) :
    let M := T.lift I J hI hF R
    let p := bm6_activeMass I E
    M.Admissible ∧ M.Rev = p.toReal * R.Rev ∧ p.toReal * R.GFT ≤ M.GFT := by
  classical
  let M := T.lift I J hI hF R
  let p := bm6_activeMass I E
  let φ := bmMapProfile T.f T.g
  have hμ : (typeMeasure I).restrict T.active = p • typeMeasure (bm6_condMarket I E) := hTE ▸ bm6_cond_profile I hI E hpos
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hpt : p ≠ ⊤ := by
    apply ENNReal.mul_ne_top <;> apply ENNReal.prod_ne_top <;> intro _ _ <;> exact measure_ne_top _ _
  have hmg : (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1-θ.2 e.1.2)*M.x e θ| ∂typeMeasure I) < ⊤ := by
    apply gaGains I hI hfin M C
    rintro θ e ⟨ω,hω⟩
    by_cases ht : θ ∈ T.active
    · exact hlow θ ht _ _
    · simp [M,ReportTranslation.lift,ht] at hω
  let payabs (θ : Profile B S) := ∑' z, ENNReal.ofReal |R.pay θ z|
  have hpa (θ : Profile B S) : (∑' z, ENNReal.ofReal |M.pay θ z|) = T.active.indicator (payabs ∘ φ) θ := by
    by_cases ht : θ ∈ T.active <;> simp [M,ReportTranslation.pay_eq,ht,payabs,φ]
  have habs : (∫⁻ θ, ∑' z, ENNReal.ofReal |M.pay θ z| ∂typeMeasure I) < ⊤ := by
    simp_rw [hpa]
    rw [lintegral_indicator T.active_meas _,hμ,lintegral_smul_measure,smul_eq_mul]
    have mp : Measurable payabs := Measurable.tsum fun z => (R.pay_meas z).abs.ennreal_ofReal
    rw [show (∫⁻ θ, (payabs ∘ φ) θ ∂typeMeasure (bm6_condMarket I E)) = _ from hp.lintegral_comp mp]
    exact ENNReal.mul_lt_top hpt.lt_top hR.1
  refine ⟨⟨habs,hmg,hint⟩,?_,?_⟩
  · let rev (θ : Profile B S) := ∑' z, R.pay θ z
    unfold Mechanism.Rev
    calc
      _ = ∫ θ, T.active.indicator (rev ∘ φ) θ ∂typeMeasure I := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro θ
        by_cases ht : θ ∈ T.active <;> simp [ReportTranslation.pay_eq,ht,rev,φ]
      _ = _ := gate_integral T.active_meas hμ hp rev (Measurable.tsum R.pay_meas)
  · have mr : Measurable R.gftIntegrand := Measurable.tsum (fun e : J.edges => gaEdgeMeas R e)
    have hir := gaInt R hR.2.1
    have hi : Integrable (T.active.indicator (R.gftIntegrand ∘ φ)) (typeMeasure I) := by
      apply (integrable_indicator_iff T.active_meas).mpr
      change Integrable _ ((typeMeasure I).restrict _)
      rw [hμ]
      exact ((hp.integrable_comp hir.aestronglyMeasurable).mpr hir).smul_measure hpt
    change p.toReal * (∫ θ, R.gftIntegrand θ ∂typeMeasure J) ≤ ∫ θ, M.gftIntegrand θ ∂typeMeasure I
    rw [← gate_integral T.active_meas hμ hp R.gftIntegrand mr]
    apply integral_mono hi (gaInt M hmg)
    intro θ
    by_cases ht : θ ∈ T.active
    · rw [indicator_of_mem ht]
      change R.gftIntegrand (φ θ) ≤ M.gftIntegrand θ
      unfold Mechanism.gftIntegrand
      rw [hE]; simp only [tsum_fintype]
      apply Finset.sum_le_sum
      intro e _
      rw [show M.x e.val θ = R.x e.val (φ θ) from (T.x_eq hI hF R θ e.val).trans (if_pos ht)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub ((hdom θ ht).1 _) ((hdom θ ht).2 _)) ENNReal.toReal_nonneg
    · rw [indicator_of_notMem ht]
      simp [M,Mechanism.gftIntegrand,T.x_eq,ht]

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm6_one_gate (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (α : ℝ) (hα : 0 ≤ α) (n : ℕ) (hp : ∀ z, I.law z (bmGate B S n z) ≠ 0) (v : ℝ) :
    let E := bmGate B S n
    let K := bm6_condMarket I E
    let J := K.withLaws (bmGridLaw K n)
    (v : EReal) ≤ Valpha J α → (((bm6_activeMass I E).toReal * v : ℝ) : EReal) ≤ Valpha I α := by
  classical
  let E := bmGate B S n
  let K := bm6_condMarket I E
  let G := bmGridLaw K n
  let J := K.withLaws G
  let T := bm6T B S n
  let D := fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)
  let p := (bm6_activeMass I E).toReal
  have hK := bm6_cond_valid I hI E hp
  have hG := bmGridLaw_finite K hK n
  have hJ := b4_validJ K hK G (fun u => (hG u).1)
  have hdom := b4_domainJ K hK G (fun u => (hG u).1) D (fun u => (hG u).2)
  have hmap := bm6T_map K hK n
  have hl : -bmLevel n ≤ bmLevel n := by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd (u : B ⊕ S) : bm4Domain (-bmLevel n) (bmLevel n) (D u) :=
    Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩
  change (v : EReal) ≤ Valpha J α → ((p*v : ℝ) : EReal) ≤ Valpha I α
  intro hval
  apply bm6_scale_sup I J α v p (bm6_mass_pos I hI E hp) hval
  intro A had hbic hir
  let R := bm6_reprice A D (fun _ => (bmUniformGrid n).finite_toSet)
  obtain ⟨hr,hmB,hmS,henv,hgain,hrev⟩ := bm6_reprice_properties J hJ D
    (fun _ => (bmUniformGrid n).finite_toSet) hdom A had hbic hir
  have hr' := bm_normalized_ic_ir hJ (-bmLevel n) (bmLevel n) hl D
    (fun _ => Or.inl (bmUniformGrid n).finite_toSet) hdom R henv hmB hmS
  have hk' := b4LiftIC (-bmLevel n) (bmLevel n) hl D hd false hK hJ rfl R henv hdom hr'.1 hr'.2
    (by simp) hmap (bm6_cond_active I hI n hp)
  have hi' := bm6_gate_ic I hI E hp T (bm6T_active n) J rfl R hk'.1 hk'.2
  have hh : ∀ θ ∈ T.active, ∀ i j, θ.2 j - θ.1 i ≤ bmLevel n - (-bmLevel n) := by
    intro θ hθ i j
    rw [bm6T_active] at hθ
    exact sub_le_sub (hθ.2 j) (hθ.1 i)
  have hint := b4Interim T hI (show J.family = I.family from rfl) R D henv (bm6T_mem n)
  obtain ⟨had',hR',hG'⟩ := bm6_gated_accounting I J hI hfin E hp T (bm6T_active n)
    rfl rfl R hr hmap _ hh (bm6T_favorable n) hint
  let M := T.lift I J hI rfl R
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hobj : p*(A.GFT+α*A.Rev) ≤ M.GFT+α*M.Rev := by
    change M.Rev = p*R.Rev at hR'
    change p*R.GFT ≤ M.GFT at hG'
    change A.GFT = R.GFT at hgain
    change A.Rev ≤ R.Rev at hrev
    rw [hR',hgain,mul_add]
    exact add_le_add hG' (by calc p * (α * A.Rev) ≤ p * (α * R.Rev) := by gcongr
                                _ = α * (p * R.Rev) := by ring)
  unfold Valpha ValphaOn
  exact le_iSup_of_le M (le_iSup_of_le (And.intro had' (And.intro hi'.1 hi'.2)) (EReal.coe_le_coe_iff.mpr hobj))
end BilatMatch
open BilatMatch
theorem proven (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤)
    (hdiscrete :
      ∀ (GB : B → Measure ℝ) (GS : S → Measure ℝ),
        (∀ i, IsFiniteSupport (GB i)) → (∀ j, IsFiniteSupport (GS j)) →
          let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
          FB J < ⊤ → ((β * (FB J).toReal : ℝ) : EReal) ≤ Valpha J α) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  classical
  let E := bmGate B S
  let K := fun n => bm6_condMarket I (E n)
  let J := fun n => (K n).withLaws (bmGridLaw (K n) n)
  obtain ⟨hevent,hlim⟩ := bmGate_grid_converges I hI hfin
  apply le_of_tendsto (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul hlim))
  filter_upwards [hevent] with n hn
  obtain ⟨hp,hf⟩ := hn
  have hk := bm6_cond_valid I hI (E n) hp
  have hs u : IsFiniteSupport (bmGridLaw (K n) n u) :=
    ⟨(bmGridLaw_finite (K n) hk n u).1, bmUniformGrid n,(bmGridLaw_finite (K n) hk n u).2⟩
  have hv : (((β * (FB (J n)).toReal) : ℝ) : EReal) ≤ Valpha (J n) α :=
    hdiscrete (fun i => bmGridLaw (K n) n (.inl i)) (fun j => bmGridLaw (K n) n (.inr j))
      (fun i => hs (.inl i)) (fun j => hs (.inr j)) hf
  have ht := bm6_one_gate I hI hfin α hα n hp (β*(FB (J n)).toReal) hv
  change ((β * ((bm6_activeMass I (E n)).toReal * (FB (J n)).toReal) : ℝ) : EReal) ≤ _
  rw [mul_left_comm β]
  exact ht
end
end ProofB6

namespace Proof35
open _root_.BilatMatch

section
open Filter Set
open scoped Topology
namespace BilatMatch

/-- Varying strictly positive buyer weights suffices to obtain one mass vector
meeting every target, even if the saddle-point buyer weights vanish. -/
theorem bm35_weights {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (hc : Convex ℝ K) (g : Fin n → (Fin n → ℝ) → ℝ)
    (hcont : ∀ i, ContinuousOn (g i) K) (hcv : ∀ i, ConcaveOn ℝ K (g i))
    (hw : ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∃ m ∈ K, 0 ≤ ∑ i, w i * g i m) : ∃ m ∈ K, ∀ i, 0 ≤ g i m := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => exact ⟨hne.choose,hne.choose_spec,fun i => isEmptyElim i⟩
  | inr h =>
    let X := stdSimplex ℝ (Fin n)
    let P (w : Fin n → ℝ) (m : Fin n → ℝ) := ∑ i, w i * g i m
    have hXn : X.Nonempty := ⟨_,single_mem_stdSimplex ℝ h.some⟩
    have hXc : Convex ℝ X := convex_stdSimplex ℝ _
    have hpcont (m : Fin n → ℝ) : Continuous (fun w => P w m) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
    have hpcv (m : Fin n → ℝ) : ConvexOn ℝ X (fun w => P w m) := by
      refine ⟨hXc,fun w hw y hy a b ha hb hab => ?_⟩
      unfold P
      simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
        ← Finset.mul_sum,le_refl]
    have hPcont (w : Fin n → ℝ) : ContinuousOn (P w) K :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hcont i)
    have hPcv (w : Fin n → ℝ) (h : w ∈ X) : ConcaveOn ℝ K (P w) := by
      refine ⟨hc, fun m hm v hv a b ha hb hab => ?_⟩
      change a * (∑ i, w i * g i m) + b * (∑ i, w i * g i v) ≤ _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = w i * (a * g i m + b * g i v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hcv i).2 hm hv ha hb hab) (h.1 i)
    obtain ⟨w,hwX,m,hm,hsp⟩ := Sion.exists_isSaddlePointOn (f := P) hXn hXc
      (isCompact_stdSimplex ℝ _) (fun m _ => (hpcont m).continuousOn.lowerSemicontinuousOn)
      (fun m _ => (hpcv m).quasiconvexOn) hc hne hK
      (fun w _ => (hPcont w).upperSemicontinuousOn) (fun w hw => (hPcv w hw).quasiconcaveOn)
    obtain ⟨u,hu,hmax⟩ := hK.exists_isMaxOn hne (continuousOn_finsetSum _ (fun i _ => hcont i))
    refine ⟨m,hm,?_⟩
    intro j
    have hvertex (z) (hz : z ∈ K) : P w z ≤ g j m := by
      have hs := hsp (Pi.single j 1) (single_mem_stdSimplex ℝ j) z hz
      simpa [P,Pi.single_apply] using hs
    have hb (ε : ℝ) (hε : 0 < ε) : 0 ≤ g j m + ε * ∑ i, g i u := by
      let v := fun i => w i + ε
      have hv (i) : 0 < v i := add_pos_of_nonneg_of_pos (hwX.1 i) hε
      have hsum : 0 < ∑ i, v i := Finset.sum_pos (by intro i hi; exact hv i) Finset.univ_nonempty
      have hn : ∑ i, v i / (∑ k, v k) = 1 := by rw [← Finset.sum_div, div_self hsum.ne']
      obtain ⟨z,hz,hzv⟩ := hw _ (fun i => div_pos (hv i) hsum) hn
      have hpos : 0 ≤ ∑ i, v i * g i z := by
        have hprod := mul_nonneg hsum.le hzv
        rwa [Finset.mul_sum,Finset.sum_congr rfl (fun i _ => show (∑ k, v k) * (v i / (∑ k, v k) * g i z) = v i * g i z by field_simp)] at hprod
      simp only [v,add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hpos
      exact hpos.trans <| add_le_add (hvertex z hz) (mul_le_mul_of_nonneg_left (hmax hz) hε.le)
    have hlim : Tendsto (fun k : ℕ => g j m + 1 / ((k:ℝ) + 1) * ∑ i, g i u)
        atTop (𝓝 (g j m)) := by
      simpa using (tendsto_const_nhds (x:=g j m)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x:=∑ i,g i u)))
    exact ge_of_tendsto' hlim (fun n => hb _ (by positivity))
end BilatMatch
end

section
open Set
namespace BilatMatch

/-- Minimizing total mass selects a least element, with monotonicity across
caps, whenever the smaller feasible set is stable under minima with the larger. -/
theorem bm35_select_nested {n : ℕ} {C : Type*} [Preorder C] (F : C → Set (Fin n → ℝ))
    (hK : ∀ c, IsCompact (F c)) (hne : ∀ c, (F c).Nonempty)
    (hmin : ∀ c d, c ≤ d → ∀ m ∈ F c, ∀ m' ∈ F d, (m ⊓ m') ∈ F c) :
    ∃ m : C → Fin n → ℝ, (∀ c, m c ∈ F c) ∧
      (∀ c d, c ≤ d → ∀ z ∈ F d, m c ≤ z) ∧ Monotone m := by
  classical
  choose m hm hopt using fun c =>
    (hK c).exists_isMinOn (hne c) (f := fun m : Fin n → ℝ => ∑ i, m i) (by fun_prop)
  have hleast (c d) (hcd : c ≤ d) (z) (hz : z ∈ F d) : m c ≤ z := by
    have hl := hopt c (hmin c d hcd _ (hm c) z hz)
    intro i
    by_contra! hi
    have hlt : ∑ k, (m c ⊓ z) k < ∑ k, m c k :=
      Finset.sum_lt_sum (fun k _ => min_le_left _ _) ⟨i,Finset.mem_univ _,(min_le_right _ _).trans_lt hi⟩
    exact (not_lt_of_ge hl) hlt
  exact ⟨m,hm,hleast,fun c d h => hleast c d h _ (hm d)⟩

theorem bm35_lagrangian_min {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : Monotone v)
    (C : ℝ → ℝ) (m z : Fin n → ℝ) (i : Fin n) (hi : m i ≤ z i) :
    massLagrangian α v C m i ≤ massLagrangian α v C (m ⊓ z) i := by
  have hsum : ∑ t ∈ Finset.univ.filter (· < i), (nextVal v t - v t) * (m ⊓ z) t ≤
      ∑ t ∈ Finset.univ.filter (· < i), (nextVal v t - v t) * m t := by
    apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_left (min_le_left _ _)
    apply sub_nonneg.mpr
    unfold nextVal
    split
    · exact hv (show t.val ≤ t.val+1 from Nat.le_succ _)
    · exact le_rfl
  unfold massLagrangian
  simp only [Pi.inf_apply, inf_of_le_left hi]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsum hα) _

/-- Pointwise minima preserve all the smaller cap's typewise bounds. -/
theorem bm35_mass_min {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : Monotone v)
    (C : ℝ → ℝ) {q q' : ℝ} {m z : Fin n → ℝ} (hm : m ∈ massPolytope n q)
    (hz : z ∈ massPolytope n q') {b b' : Fin n → ℝ} (hb : b ≤ b')
    (hmc : ∀ i, b i ≤ massLagrangian α v C m i)
    (hzc : ∀ i, b' i ≤ massLagrangian α v C z i) :
    m ⊓ z ∈ massPolytope n q ∧ ∀ i, b i ≤ massLagrangian α v C (m ⊓ z) i := by
  refine ⟨⟨fun i => ⟨le_min (hm.1 i).1 (hz.1 i).1, (min_le_left _ _).trans (hm.1 i).2⟩,
    hm.2.inf hz.2⟩,?_⟩
  intro i
  rcases le_total (m i) (z i) with h|h
  · exact (hmc i).trans (bm35_lagrangian_min α hα v hv C m z i h)
  · rw [inf_comm]
    exact ((hb i).trans (hzc i)).trans (bm35_lagrangian_min α hα v hv C z m i h)

end BilatMatch
end

section
open Set
namespace BilatMatch 

private theorem bm35_mass_compact {n : ℕ} (q : ℝ) : IsCompact (massPolytope n q) := by
  have he : massPolytope n q = Set.Icc (0 : Fin n → ℝ) (fun _ => q) ∩ {m | Monotone m} := by
    ext m
    change ((∀i, 0 ≤ m i ∧ m i ≤ q) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨h,hm⟩ => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,hm⟩,
      fun ⟨⟨hl,hu⟩,hm⟩ => ⟨fun i => ⟨hl i,hu i⟩,hm⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right isClosed_monotone

private theorem bm35_mass_convex {n : ℕ} (q : ℝ) : Convex ℝ (massPolytope n q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),?_⟩,?_⟩
  · change a*x i + b*y i ≤ q
    calc _ ≤ a*q+b*q := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha) (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
         _ = q := by rw [←add_mul,hab,one_mul]
  · exact fun i j hij => add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha) (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

private theorem bm35_Lcont {n : ℕ} (α : ℝ) (v : Fin n → ℝ) {C : ℝ → ℝ}
    (hC : ContinuousOn C (Set.Icc 0 1)) {q : ℝ} (hq : q ≤ 1) (i : Fin n) :
    ContinuousOn (fun m => massLagrangian α v C m i) (massPolytope n q) := by
  have hc : ContinuousOn (fun m => C (m i)) (massPolytope n q) :=
    hC.comp (continuous_apply i).continuousOn (fun m hm => ⟨(hm.1 i).1,(hm.1 i).2.trans hq⟩)
  unfold massLagrangian
  apply ContinuousOn.sub
  · exact (continuousOn_const.mul (continuous_apply i).continuousOn).sub hc
  · fun_prop

private theorem bm35_Lconcave {n : ℕ} (α : ℝ) (v : Fin n → ℝ) {C : ℝ → ℝ}
    (hC : ConvexOn ℝ (Set.Icc 0 1) C) {q : ℝ} (hq : q ≤ 1) (i : Fin n) :
    ConcaveOn ℝ (massPolytope n q) (fun m => massLagrangian α v C m i) := by
  refine ⟨bm35_mass_convex _,?_⟩
  intro x hx y hy a b ha hb hab
  have hcomp := hC.2 (show x i ∈ Set.Icc 0 1 from ⟨(hx.1 i).1,(hx.1 i).2.trans hq⟩)
      (show y i ∈ Set.Icc 0 1 from ⟨(hy.1 i).1,(hy.1 i).2.trans hq⟩) ha hb hab
  simp only [smul_eq_mul] at hcomp
  let A := Finset.univ.filter (· < i)
  have hsum : (∑ t ∈ A, (nextVal v t - v t) * (a*x t + b*y t)) =
      a * ∑ t ∈ A, (nextVal v t - v t)*x t + b * ∑ t ∈ A, (nextVal v t-v t)*y t := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [massLagrangian,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change a * _ + b * _ ≤ _ - α * ∑ t ∈ A, (nextVal v t - v t) * (a * x t + b * y t)
  rw [hsum]
  dsimp only [A]
  linarith only [hcomp]

theorem bm35_coordinated {n : ℕ} {Cap : Type*} [Preorder Cap] (α : ℝ) (hα : 0 ≤ α)
    (v : Fin n → ℝ) (hv : Monotone v) (C : ℝ → ℝ)
    (hcont : ContinuousOn C (Set.Icc 0 1)) (hconv : ConvexOn ℝ (Set.Icc 0 1) C)
    (q : Cap → ℝ) (hq : ∀ c, q c ∈ Set.Icc 0 1)
    (b : Cap → Fin n → ℝ) (hb : Monotone b)
    (hw : ∀ c (w : Fin n → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
       ∃ m ∈ massPolytope n (q c), ∑ i, w i*b c i ≤ ∑ i, w i*massLagrangian α v C m i) :
    ∃ m : Cap → Fin n → ℝ, Monotone m ∧ ∀ c, m c ∈ massPolytope n (q c) ∧
      ∀ i, b c i ≤ massLagrangian α v C (m c) i := by
  classical
  let F (c : Cap) := {m ∈ massPolytope n (q c) | ∀ i, b c i ≤ massLagrangian α v C m i}
  have hne (c : Cap) : (F c).Nonempty := by
    let K := massPolytope n (q c)
    have hK : K.Nonempty := ⟨fun _ => 0, fun _ => ⟨le_rfl,(hq c).1⟩, monotone_const⟩
    obtain ⟨m,hm,hg⟩ := bm35_weights (bm35_mass_compact _) hK (bm35_mass_convex _)
      (fun i m => massLagrangian α v C m i - b c i)
      (fun i => (bm35_Lcont α v hcont (hq c).2 i).sub continuousOn_const)
      (fun i => (bm35_Lconcave α v hconv (hq c).2 i).sub (convexOn_const _ (bm35_mass_convex _)))
      (fun w hpos hw1 => by
        obtain ⟨z,hz,hv⟩ := hw c w hpos hw1
        exact ⟨z,hz,by simpa only [mul_sub,Finset.sum_sub_distrib,sub_nonneg] using hv⟩)
    exact ⟨m,hm,fun i => sub_nonneg.mp (hg i)⟩
  have hK (c : Cap) : IsCompact (F c) := by
    let K := massPolytope n (q c)
    have : CompactSpace K := isCompact_iff_compactSpace.mp (bm35_mass_compact _)
    let H := {m : K | ∀ i, b c i ≤ massLagrangian α v C m.val i}
    have hclosed : IsClosed H := by
      dsimp only [H]
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      exact isClosed_le continuous_const (continuousOn_iff_continuous_restrict.mp (bm35_Lcont α v hcont (hq c).2 i))
    have he : F c = Subtype.val '' H := by
      ext m
      constructor
      · intro hm
        exact Set.mem_image_of_mem Subtype.val (show (⟨m,hm.1⟩ : K) ∈ H from hm.2)
      · rintro ⟨w,hw,heq⟩
        rw [←heq]
        exact ⟨w.property,hw⟩
    rw [he]
    exact hclosed.isCompact.image continuous_subtype_val
  have hf (c d : Cap) (hcd : c ≤ d) (m z : Fin n → ℝ) (hm : m ∈ F c) (hz : z ∈ F d) :
      (m ⊓ z) ∈ F c := bm35_mass_min α hα v hv C hm.1 hz.1 (hb hcd) hm.2 hz.2
  obtain ⟨m,hm,_,hmono⟩ := bm35_select_nested F hK hne (fun c d hcd m hm z hz => hf c d hcd m z hm hz)
  exact ⟨m,hmono,hm⟩
end BilatMatch
end

section
open Set
namespace BilatMatch

theorem bm35_buyer_rent {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (h : ℝ → ℝ) (i : Fin n) :
    buyerRent (Set.range v) h (v i) =
      ∑ t ∈ Finset.univ.filter (· < i), (nextVal v t-v t)*h (v t) := by
  classical
  let P := Finset.univ.filter (· < i)
  let e : Fin n ↪ ℝ := ⟨v,hv.injective⟩
  have he : {x | x ∈ Set.range v ∧ x < v i} = (P.map e : Finset ℝ) := by
    ext x
    constructor
    · rintro ⟨⟨k,rfl⟩,hk⟩
      exact Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.lt_iff_lt.mp hk⟩,rfl⟩
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨k,rfl⟩,hv (Finset.mem_filter.mp hk).2⟩
  have hnext (k : Fin n) (hk : k ∈ P) : succIn (Set.range v) (v k) = nextVal v k := by
    have hki : k < i := (Finset.mem_filter.mp hk).2
    have hlt : k.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hki) i.isLt
    let j : Fin n := ⟨k.val + 1,hlt⟩
    have hkj : k < j := show k.val < k.val + 1 from Nat.lt_succ_self _
    unfold nextVal
    rw [dif_pos hlt]
    apply IsLeast.csInf_eq
    refine ⟨⟨⟨j,rfl⟩,hv hkj⟩,?_⟩
    rintro x ⟨⟨z,rfl⟩,hz⟩
    exact hv.monotone (show j ≤ z from Nat.succ_le_of_lt (hv.lt_iff_lt.mp hz))
  unfold buyerRent
  rw [if_pos (Set.finite_range v),he, finsum_mem_eq_finite_toFinset_sum _ (P.map e).finite_toSet,
    Finset.finite_toSet_toFinset,Finset.sum_map]
  exact Finset.sum_congr rfl (fun t ht => by change (succIn (Set.range v) (v t)-v t)*h (v t) = _; rw [hnext t ht])

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm35_cutoff_bounds (F : Measure ℝ) (m c : ℝ) :
    0 ≤ cutoffAlloc F m c ∧ cutoffAlloc F m c ≤ 1 := by
  classical
  unfold cutoffAlloc
  split
  · exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · split <;> norm_num

private theorem bm35_cdf (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [← Set.Iio_insert,← Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm35_cutoff_antitone (F : Measure ℝ) [IsFiniteMeasure F] (m : ℝ) :
    Antitone (cutoffAlloc F m) := by
  classical
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hF : F.real (Iic x) ≤ F.real (Iio y) := measureReal_mono (fun _ hx => lt_of_le_of_lt hx hxy)
  have htest : 0 < cutoffAlloc F m y → F.real (Iio y) < m := by
    unfold cutoffAlloc
    split_ifs with ha hy
    · intro h
      have hh := lt_of_lt_of_le h (min_le_right _ _)
      have hp := lt_of_lt_of_le h (min_le_right _ _)
      have hd : 0 < (F {y}).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
      have hp' := lt_of_le_of_ne (le_max_left 0 _) (ne_of_lt hh)
      have hq : 0 < (m - (F (Iio y)).toReal) / (F {y}).toReal :=
        (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
      exact sub_pos.mp ((div_pos_iff_of_pos_right hd).mp hq)
    · intro _
      exact (measureReal_mono Iio_subset_Iic_self).trans_lt hy
    · simp
  by_cases hpos : 0 < cutoffAlloc F m y
  · have hm : F.real (Iic x) < m := hF.trans_lt (htest hpos)
    have hxone : cutoffAlloc F m x = 1 := by
      unfold cutoffAlloc
      split_ifs with h h'
      · apply min_eq_left
        apply le_trans _ (le_max_right _ _)
        have hp : 0 < (F {x}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
        apply (le_div_iff₀ hp).mpr
        rw [bm35_cdf] at hm
        change (F (Iio x)).toReal + (F {x}).toReal < m at hm
        linarith only [hm]
      · rfl
      · exact False.elim (h' hm)
    rw [hxone]
    exact (bm35_cutoff_bounds _ _ _).2
  · exact (le_of_not_gt hpos).trans (bm35_cutoff_bounds _ _ _).1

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
open MeasureTheory Set
namespace BilatMatch

theorem bm35_int_atoms {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ = ∑ t ∈ D, μ.real {t} * f t := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hfull, smul_eq_mul] using
    (setIntegral_finset (μ := μ) D (IntegrableOn.finset (f := f)))

private theorem bm35_leftReal {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Iio x) = ∑ y ∈ D, if y < x then μ.real {y} else 0 := by
  classical
  let P := D.filter (· < x)
  have he : Iio x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change t < x ↔ t ∈ D.filter (· < x)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm35_finite_seller_rent {μ : Measure ℝ} (hf : IsFiniteSupport μ) (q : ℝ → ℝ) :
    ∫ c, sellerRent (atoms μ) q c ∂μ = ∫ c, (virtualCost μ c - c) * q c ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms μ := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂μ, t ∈ D := by simpa [D] using ha
  let Δ := fun x => (x - predIn (atoms μ) x) * q x
  have hrep (c : ℝ) : sellerRent (atoms μ) q c = ∑ z ∈ D, if c < z then Δ z else 0 := by
    unfold sellerRent
    rw [if_pos hs]
    let P := D.filter (c < ·)
    have he : {z | z ∈ atoms μ ∧ c < z} = (P : Set ℝ) := by ext t; simp [P,D]
    rw [he, finsum_mem_eq_finite_toFinset_sum _ P.finite_toSet]
    rw [Finset.finite_toSet_toFinset]
    exact Finset.sum_filter _ _
  have hcoef (c : ℝ) (hc : c ∈ D) :
      μ.real (Iio c) * Δ c = μ.real {c} * ((virtualCost μ c - c) * q c) := by
    have hcm : 0 < μ {c} := ((show c ∈ atoms μ from (hD ▸ hc)) : _)
    have hprob : (μ {c}).toReal ≠ 0 := (ENNReal.toReal_pos hcm.ne' (measure_ne_top _ _)).ne'
    by_cases hlow : ∃ y ∈ atoms μ, y < c
    · simp only [virtualCost, if_pos hlow, add_sub_cancel_left, Δ, predIn, measureReal_def]
      field_simp
    · have hz : μ.real (Iio c) = 0 := by
        rw [bm35_leftReal hfull]
        apply Finset.sum_eq_zero
        intro y hy
        exact if_neg fun hyc => hlow ⟨y,hD ▸ hy,hyc⟩
      simp [virtualCost, hlow, hz]
  rw [bm35_int_atoms hfull, bm35_int_atoms hfull]
  simp_rw [hrep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←hcoef c hc, bm35_leftReal hfull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < c <;> simp [h]

theorem bm35_finite_seller_virtual {μ : Measure ℝ} (hf : IsFiniteSupport μ)
    (α : ℝ) (q : ℝ → ℝ) :
    ∫ c, ((1+α)*c*q c + α*sellerRent (atoms μ) q c) ∂μ =
      ∫ c, alphaVirtualCost α μ c * q c ∂μ := by
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂μ, t ∈ hs.toFinset := by simpa using ha
  have hint (f : ℝ → ℝ) : Integrable f μ := by
    have h := IntegrableOn.finset (μ := μ) (s := hs.toFinset) (f := f)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h
  rw [integral_add (hint _) (hint _), integral_const_mul, bm35_finite_seller_rent hf q,
    ←integral_const_mul, ←integral_add (hint _) (hint _)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by unfold alphaVirtualCost; ring

end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_expected_interval_rent {F : Measure ℝ} [IsFiniteMeasure F] {l u : ℝ} (hlu : l < u)
    (hsupp : ∀ᵐ c ∂F, c ∈ Icc l u) {q : ℝ → ℝ} (hq : Measurable q)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ c, |q c| ≤ K) :
    Integrable (sellerRent (Icc l u) q) F ∧
    ∫ c, sellerRent (Icc l u) q c ∂F =
    ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let ν := (volume : Measure ℝ).restrict (Icc l u)
  let g (c t : ℝ) := if c ≤ t then q t else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then q p.2 else 0)
    exact (hq.comp measurable_snd).ite (measurableSet_le measurable_fst measurable_snd) measurable_const
  have hg : Integrable (Function.uncurry g) (F.prod ν) := by
    let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Icc l u)) from inferInstance
    exact (integrable_const K).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p => by
      change |if p.1 ≤ p.2 then q p.2 else 0| ≤ K
      split <;> simp_all)
  have hrow : sellerRent (Icc l u) q =ᵐ[F] fun c => ∫ t, g c t ∂ν := by
      filter_upwards [hsupp] with c hc
      rw [sellerRent,if_neg (Set.Icc_infinite hlu).not_finite,csSup_Icc hlu.le,
        intervalIntegral.integral_of_le hc.2, ← integral_Icc_eq_integral_Ioc]
      change _ = ∫ t, (Ici c).indicator q t ∂volume.restrict (Icc l u)
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      congr 2
      ext t
      constructor
      · intro ht
        exact ⟨ht.1,hc.1.trans ht.1,ht.2⟩
      · intro ht
        exact ⟨ht.1,ht.2.2⟩
  refine ⟨hg.integral_prod_left.congr hrow.symm, ?_⟩
  calc
    _ = ∫ c, ∫ t, g c t ∂ν ∂F := integral_congr_ae hrow
    _ = ∫ t, ∫ c, g c t ∂F ∂ν := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change (∫ c, (Iic t).indicator (fun _ => q t) c ∂F) = _
        rw [integral_indicator_const _ measurableSet_Iic]
        rfl

end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_virtual_premium {F : Measure ℝ} {l u α : ℝ} {f q : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (hq : Measurable q) {K : ℝ} (hb : ∀ c, |q c| ≤ K) :
    let premium := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
    Integrable premium F ∧
    ∫ c, premium c ∂F = α * ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let : IsProbabilityMeasure F := hF.2.2.1
  let C (t : ℝ) := (F (Iic t)).toReal
  have hC : Monotone C := fun a b h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Iic_subset_Iic.mpr h))
  have hC1 (t : ℝ) : C t ≤ 1 := by
    change (F (Iic t)).toReal ≤ 1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)
  let p := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun x => ENNReal.ofReal (f x)
  have hρ : Measurable ρ := hF.2.1.ennreal_ofReal
  have hfin : ∀ᵐ t ∂ν, ρ t < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Ioo l u)) from inferInstance
  have hCint : Integrable (fun t => C t * q t) ν := by
    refine (integrable_const K).mono' (hC.measurable.mul hq).aestronglyMeasurable (ae_of_all _ ?_)
    intro t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ C t from ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hC1 t)).trans (hb t)
  have heq : (fun t => (ρ t).toReal • p t) =ᵐ[ν] (fun t => α * (C t * q t)) := by
    filter_upwards [hF.2.2.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hti
    dsimp [p,ρ,C]
    rw [ENNReal.toReal_ofReal ht.le,intervalAlphaCost,if_neg (not_le.mpr hti.1)]
    field_simp [ht.ne']
    <;> ring
  have hintD : Integrable p (ν.withDensity ρ) :=
    (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable hfin).mpr
      ((hCint.const_mul α).congr heq.symm)
  have hintA : Integrable p (F {l} • Measure.dirac l) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  have hFce : F = F {l} • Measure.dirac l + ν.withDensity ρ := hF.2.2.2.2
  change Integrable p F ∧ _
  refine ⟨(hFce.symm ▸ (hintA.add_measure hintD) : Integrable p F), ?_⟩
  change (∫ c, p c ∂F) = _
  calc
    _ = ∫ c, p c ∂(F {l} • Measure.dirac l + ν.withDensity ρ) :=
      congrArg (fun μ : Measure ℝ => ∫ c, p c ∂μ) hFce
    _ = ∫ t, (ρ t).toReal • p t ∂ν := by
      rw [integral_add_measure hintA hintD, integral_smul_measure, integral_dirac,
        integral_withDensity_eq_integral_toReal_smul hρ hfin]
      simp [p,intervalAlphaCost]
    _ = ∫ t, α * (C t * q t) ∂ν := integral_congr_ae heq
    _ = _ := by rw [integral_const_mul]; dsimp only [ν,C]; rw [restrict_Ioo_eq_restrict_Icc]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm35_virtual_law {F : Measure ℝ} {DS : Set ℝ} {τ : ℝ → ℝ} {α : ℝ}
    (hF : IsAlphaWeaklyRegular α F DS τ) {q : ℝ → ℝ} (hm : Measurable q)
    (hb : ∀ c, |q c| ≤ 1) :
    ∫ c, ((1+α)*c*q c + α*sellerRent DS q c) ∂F = ∫ c, τ c*q c ∂F := by
  rcases hF.1 with ⟨hf,rfl,rfl⟩ | ⟨l,u,f,hr,rfl,rfl⟩
  · exact bm35_finite_seller_virtual hf α q
  · have : IsProbabilityMeasure F := hr.2.2.1
    have ha := bm_interval_ae hr
    have hp := bm38_virtual_premium (α:=α) hr hm hb
    obtain ⟨hint,heint⟩ := bm38_expected_interval_rent hr.1 ha hm zero_le_one hb
    have hbase : Integrable (fun t => t*q t) F := by
      apply (integrable_const (|l|+|u|)).mono' (measurable_id.mul hm).aestronglyMeasurable
      filter_upwards [ha] with t ht
      change |t*q t| ≤ |l|+|u|
      rw [abs_mul]
      have ht' : |t| ≤ |l|+|u| := abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],
        by linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
      calc _ ≤ |t| * 1 := by gcongr; exact hb t
           _ ≤ _ := by simpa using ht'
    let base := fun c => (1+α) * (c*q c)
    let prem := fun c => (intervalAlphaCost α F l f c - (1+α)*c) * q c
    have hL : (fun c => (1+α)*c*q c+α*sellerRent (Icc l u) q c) =
        fun c => base c+α*sellerRent (Icc l u) q c := by funext c; dsimp [base]; ring
    have hR : (fun c => intervalAlphaCost α F l f c*q c) = fun c => base c+prem c := by
      funext c; dsimp [base,prem]; ring
    rw [hL,hR,integral_add (hbase.const_mul _) (hint.const_mul α),
      integral_add (hbase.const_mul _) hp.1]
    simp only [integral_const_mul, heint]
    exact congrArg _ hp.2.symm

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm35_cdf_atom (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [←Set.Iio_insert, ←Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm35_pivot {F : Measure ℝ} (hf : IsFiniteSupport F) {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∃ c ∈ atoms F, F.real (Iio c) ≤ m ∧ m ≤ F.real (Iic c) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms F := hs.coe_toFinset
  have hac : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using ha
  have hd : D.Nonempty := hac.exists
  let U := D.max' hd
  have hU : F.real (Iic U) = 1 := by
    rw [←probReal_univ (μ:=F)]
    apply measureReal_congr
    filter_upwards [hac] with t ht
    exact propext ⟨fun _ => trivial,fun _ => D.le_max' _ ht⟩
  let K := D.filter fun c => m ≤ F.real (Iic c)
  have hk : K.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨D.max'_mem _,hU ▸ hm.2⟩⟩
  let c := K.min' hk
  have hc := Finset.mem_filter.mp (K.min'_mem hk)
  refine ⟨c,hD ▸ hc.1,?_,hc.2⟩
  let L := D.filter (· < c)
  by_cases hn : L.Nonempty
  · let d := L.max' hn
    have hd := Finset.mem_filter.mp (L.max'_mem hn)
    have he : F.real (Iio c) = F.real (Iic d) := by
      apply measureReal_congr
      filter_upwards [hac] with t ht
      apply propext
      change t < c ↔ t ≤ d
      exact ⟨fun h => L.le_max' t (Finset.mem_filter.mpr ⟨ht,h⟩),fun h => h.trans_lt hd.2⟩
    rw [he]
    by_contra! h
    exact (not_le_of_gt hd.2) (K.min'_le d (Finset.mem_filter.mpr ⟨hd.1,h.le⟩))
  · suffices he : F.real (Iio c) = 0 by rw [he]; exact hm.1
    rw [←measureReal_empty (μ := F)]
    apply measureReal_congr
    filter_upwards [hac] with t ht
    apply propext
    exact ⟨fun h => (hn ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim,fun h => h.elim⟩

theorem bm35_pivot_rule {F : Measure ℝ} [IsFiniteMeasure F] {m c : ℝ} (hc : c ∈ atoms F)
    (hlo : F.real (Iio c) ≤ m) (hhi : m ≤ F.real (Iic c)) :
    (∀ x ∈ atoms F, x < c → cutoffAlloc F m x = 1) ∧
    cutoffAlloc F m c = (m-F.real (Iio c))/F.real {c} ∧
    (∀ x ∈ atoms F, c < x → cutoffAlloc F m x = 0) := by
  classical
  have hP (x : ℝ) (hx : x ∈ atoms F) : 0 < F.real {x} := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  refine ⟨?_,?_,?_⟩
  · intro x hx hxc
    rw [cutoffAlloc, if_pos (show 0 < F {x} from hx),min_eq_left]
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (hP _ hx)).mpr
    have he : F.real (Iic x) ≤ F.real (Iio c) := measureReal_mono (fun _ hx => hx.trans_lt hxc)
    rw [bm35_cdf_atom] at he
    change _ ≤ m - F.real (Iio x)
    linarith
  · rw [cutoffAlloc,if_pos (show 0<F {c} from hc),max_eq_right, min_eq_right]
    · rfl
    · apply (div_le_iff₀ (hP _ hc)).mpr
      rw [bm35_cdf_atom] at hhi
      change m - F.real (Iio c) ≤ _
      linarith
    · exact div_nonneg (sub_nonneg.mpr hlo) (hP _ hc).le
  · intro x hx hcx
    rw [cutoffAlloc,if_pos (show 0<F {x} from hx),max_eq_left, min_eq_right zero_le_one]
    have he : F.real (Iic c) ≤ F.real (Iio x) := measureReal_mono (fun _ hc => hc.trans_lt hcx)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hhi.trans he)) (hP _ hx).le

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm33_left {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Iio x) = ∑ y ∈ D, if y < x then μ.real {y} else 0 := by
  classical
  let P := D.filter (· < x)
  have he : Iio x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change t < x ↔ t ∈ D.filter (· < x)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm33_finite_alloc {F : Measure ℝ} (hf : IsFiniteSupport F) {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∫ x, cutoffAlloc F m x ∂F = m := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hd : (D : Set ℝ) = atoms F := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using ha
  obtain ⟨c,hc,hlo,hhi⟩ := bm35_pivot hf hm
  obtain ⟨h1,he,h0⟩ := bm35_pivot_rule hc hlo hhi
  have hdc : c ∈ D := by rwa [← hd] at hc
  have hpos : F.real {c} ≠ 0 := (ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)).ne'
  calc
    ∫ x, cutoffAlloc F m x ∂F = ∑ x ∈ D, F.real {x} * cutoffAlloc F m x := bm35_int_atoms hfull _
    _ = ∑ x ∈ D, ((if x < c then F.real {x} else 0) +
        (if x = c then m - F.real (Iio c) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases lt_trichotomy x c with h | rfl | h
      · rw [h1 x (hd ▸ hx) h,if_pos h,if_neg h.ne]; ring
      · rw [he,if_neg (lt_irrefl _),if_pos rfl]; field_simp; ring
      · rw [h0 x (hd ▸ hx) h,if_neg h.not_gt,if_neg h.ne']; ring
    _ = m := by rw [Finset.sum_add_distrib,←bm33_left hfull]; simp [hdc]

theorem bm33_finite_integrable {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) : Integrable f F := by
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have h := IntegrableOn.finset (μ := F) (s := hs.toFinset) (f := f)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h

theorem bm33_finite_min {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ)
    (hτ : MonotoneOn τ (atoms F)) {m : ℝ} (hm : m ∈ Icc 0 1)
    (z : ℝ → ℝ) (hz : ∀ c ∈ atoms F, z c ∈ Icc 0 1) (he : ∫ c,z c ∂F = m) :
    sellerCost F τ m ≤ ∫ c, τ c * z c ∂F := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  obtain ⟨c,hc,hlo,hhi⟩ := bm35_pivot hf hm
  obtain ⟨h1,_,h0⟩ := bm35_pivot_rule hc hlo hhi
  have hp : 0 ≤ ∫ x, (τ x - τ c)*(z x-cutoffAlloc F m x) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [ha] with x hx
    rcases lt_trichotomy x c with ht | rfl | ht
    · rw [h1 x hx ht]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hx hc ht.le)) (sub_nonpos.mpr (hz x hx).2)
    · simp
    · rw [h0 x hx ht,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hτ hc hx ht.le)) (hz x hx).1
  have hfun : (fun x => (τ x-τ c)*(z x-cutoffAlloc F m x)) =
    fun x => (τ x*z x - τ x*cutoffAlloc F m x) - τ c*(z x-cutoffAlloc F m x) := by funext x; ring
  rw [hfun,integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _),
    integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _),integral_const_mul,
    integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _), he, bm33_finite_alloc hf hm,
    sub_self,mul_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm33_mass_nested (F : Measure ℝ) {m n : ℝ} (hm : m ≤ n) (c : ℝ) :
    cutoffAlloc F m c ≤ cutoffAlloc F n c := by
  classical
  unfold cutoffAlloc
  split
  · gcongr
  · split_ifs with h h' h' <;> norm_num <;> linarith

theorem bm33_support {F : Measure ℝ} [IsFiniteMeasure F] {D K : Set ℝ} (hK : IsCap D K)
    {m : ℝ} (hm : m ≤ (F K).toReal) {c : ℝ} (hc : c ∈ D) (hcK : c ∉ K) :
    cutoffAlloc F m c = 0 := by
  have hsub : K ⊆ Iio c := fun x hx => lt_of_not_ge (fun h => hcK (hK.2 x hx c hc h))
  have hlo : m ≤ F.real (Iio c) := hm.trans (measureReal_mono hsub)
  change m ≤ (F (Iio c)).toReal at hlo
  unfold cutoffAlloc
  split_ifs with h h'
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) ENNReal.toReal_nonneg)]
    exact min_eq_right zero_le_one
  · exact False.elim ((hlo.trans (measureReal_mono Iio_subset_Iic_self)).not_gt h')
  · rfl

theorem bm33_convex {F : Measure ℝ} [IsProbabilityMeasure F] (τ : ℝ → ℝ)
    (hI : ∀ m ∈ Icc 0 1, Integrable (fun c => τ c * cutoffAlloc F m c) F)
    (hA : ∀ m ∈ Icc 0 1, ∫ c,cutoffAlloc F m c ∂F = m)
    (hmin : ∀ m ∈ Icc (0:ℝ) 1, ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Icc (0:ℝ) 1) →
       ∫ c,z c ∂F = m → sellerCost F τ m ≤ ∫ c,τ c*z c ∂F) :
    ConvexOn ℝ (Icc 0 1) (sellerCost F τ) := by
  classical
  have hC : Convex ℝ (Icc (0:ℝ) 1) := convex_Icc _ _
  refine ⟨hC,fun x hx y hy a b ha hb hab => ?_⟩
  let Z := cutoffAlloc F
  have hM (m) : Measurable (Z m) := (bm35_cutoff_antitone F m).measurable
  have hZ (m) : Integrable (Z m) F := by
    apply (integrable_const (1:ℝ)).mono' (hM m).aestronglyMeasurable
    exact ae_of_all _ fun c => (abs_le.mpr ⟨by linarith [(bm35_cutoff_bounds F m c).1],(bm35_cutoff_bounds F m c).2⟩)
  let z := fun c => a*Z x c + b*Z y c
  have hz : Measurable z := (measurable_const.mul (hM x)).add (measurable_const.mul (hM y))
  have hzb (c) : z c ∈ Icc 0 1 := by
    exact hC (bm35_cutoff_bounds F x c) (bm35_cutoff_bounds F y c) ha hb hab
  have he : ∫ c,z c ∂F = a*x + b*y := by
    dsimp [z]
    rw [integral_add ((hZ x).const_mul _) ((hZ y).const_mul _),integral_const_mul,integral_const_mul,hA x hx,hA y hy]
  have H := hmin _ (hC hx hy ha hb hab) z hz hzb he
  have hfun : (fun c => τ c*z c) = fun c => a*(τ c*Z x c)+b*(τ c*Z y c) := by funext c; dsimp [z]; ring
  rw [hfun,integral_add ((hI x hx).const_mul _) ((hI y hy).const_mul _),integral_const_mul,integral_const_mul] at H
  exact H

theorem bm33_finite_continuous {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ) :
    Continuous (sellerCost F τ) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have he : sellerCost F τ = fun m => ∑ c ∈ hs.toFinset,F.real {c}*(τ c*cutoffAlloc F m c) :=
    funext fun m => bm35_int_atoms hd _
  rw [he]
  apply continuous_finsetSum
  intro c hc
  have hp : 0 < F {c} := show c ∈ atoms F from hs.mem_toFinset.mp hc
  simp only [cutoffAlloc,if_pos hp]
  fun_prop

theorem bm33_finite_regular {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ)
    (hτ : MonotoneOn τ (atoms F)) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τ c * cutoffAlloc F m c) F ∧
      (∀ c ∈ atoms F, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τ m ≤ ∫ c, τ c*z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ atoms F, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τ) (Set.Icc 0 1) ∧ ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τ) ∧
    (∀ κ : Set ℝ, IsCap (atoms F) κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ atoms F, c ∉ κ → cutoffAlloc F m c = 0) := by
  have : IsProbabilityMeasure F := hf.1
  have hi (m : ℝ) := bm33_finite_integrable hf (fun c => τ c*cutoffAlloc F m c)
  have hmin (m) (hm : m ∈ Icc (0:ℝ) 1) (z : ℝ → ℝ) (_ : Measurable z) (hb : ∀ c, z c ∈ Icc 0 1) :=
    bm33_finite_min hf τ hτ hm z (fun c _ => hb c)
  exact ⟨fun m hm => ⟨hi m,fun c _ => bm35_cutoff_bounds F m c,bm33_finite_alloc hf hm,hmin m hm⟩,
    fun _ _ _ h _ c _ => bm33_mass_nested F h c,(bm33_finite_continuous hf τ).continuousOn,
    bm33_convex τ (fun m _ => hi m) (fun _ hm => bm33_finite_alloc hf hm) hmin,
    fun _ hK _ hm _ hc hout => bm33_support hK hm.2 hc hout⟩

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm33_finite (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) (hf : IsFiniteSupport F) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τα c * cutoffAlloc F m c) F ∧
      (∀ c ∈ DS, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τα m ≤ ∫ c, τα c * z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ DS, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τα) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τα) ∧
    (∀ κ : Set ℝ, IsCap DS κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ DS, c ∉ κ → cutoffAlloc F m c = 0) := by
  obtain ⟨hD,hm⟩ := hF
  rcases hD with ⟨_,rfl,_⟩ | ⟨a,b,f,hreg,_⟩
  · apply bm33_finite_regular hf
    have hall (x : ℝ) (hx : x ∈ atoms F) : 0 < F (Ici x) := lt_of_lt_of_le hx
      (measure_mono (singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    exact fun x hx y hy h => hm ⟨hx,hall x hx⟩ ⟨hy,hall y hy⟩ h
  · exact (bm_not_regular_finite hf hreg).elim
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm38_interval_of_full_closed {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {D : Set ℝ} (hd : IsClosed D) (hfull : F Dᶜ = 0) :
    Icc l u ⊆ D := by
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun c => ENNReal.ofReal (f c)
  have hz : (ν.withDensity ρ) Dᶜ = 0 := by
    rw [hF.2.2.2.2, Measure.add_apply] at hfull
    exact (add_eq_zero.mp hfull).2
  have hν := withDensity_absolutelyContinuous' (μ:=ν) hF.2.1.ennreal_ofReal.aemeasurable
    (hF.2.2.2.1.mono (fun _ ht => (ENNReal.ofReal_pos.mpr ht).ne'))
  have hvol : volume (Dᶜ ∩ Ioo l u) = 0 := by
    simpa [ν,Measure.restrict_apply hd.measurableSet.compl] using hν hz
  have hempty := (hd.isOpen_compl.inter isOpen_Ioo).eq_empty_of_measure_zero hvol
  rw [← closure_Ioo hF.1.ne]
  apply hd.closure_subset_iff.mpr
  intro x hx
  by_contra hn
  have := (show x ∈ Dᶜ ∩ Ioo l u from ⟨hn,hx⟩)
  simpa [hempty] using this

theorem bm38_interval_ae_Ico {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : ∀ᵐ c ∂F, c ∈ Ico l u := by
  rw [hF.2.2.2.2,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hF.1]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2⟩)

end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace BilatMatch

theorem bm33_nonatom {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {c : ℝ} (hc : c ≠ l) : F {c} = 0 := by
  rw [hF.2.2.2.2,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  change F {l} * (if l ∈ ({c} : Set ℝ) then 1 else 0) + _ = 0
  rw [if_neg (show l ∉ ({c} : Set ℝ) from hc.symm),mul_zero,zero_add]
  apply withDensity_absolutelyContinuous _ _
  exact measure_singleton _

theorem bm33_cont_cdf {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f) :
    ContinuousOn (fun x => F.real (Iic x)) (Icc l u) := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  intro x hx
  let K := Icc l u
  let T (y t : ℝ) := (Iic y).indicator (fun _ : ℝ => (1:ℝ)) t
  have hT (y) : (∫ t,T y t ∂F) = F.real (Iic y) := integral_indicator_one measurableSet_Iic
  change Tendsto (fun y => F.real (Iic y)) (𝓝[K] x) (𝓝 (F.real (Iic x)))
  simp_rw [←hT]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) (Filter.Eventually.of_forall
    fun y => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun y => ae_of_all _ fun t => ?_
    by_cases ht : t ≤ y <;> simp [T,ht]
  · have hh : ∀ᵐ t ∂F, t ≠ x ∨ t = l := by
      by_cases hxl : x = l
      · exact ae_of_all _ fun t => by by_cases ht : t = x; exact Or.inr (ht.trans hxl); exact Or.inl ht
      · have hn : ∀ᵐ t ∂F, t ∉ ({x}:Set ℝ) := by
          rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using bm33_nonatom hF hxl
        exact hn.mono (fun _ h => Or.inl h)
    filter_upwards [hh] with t ht
    by_cases htx : t = x
    · subst t
      have hxl := ht.resolve_left (not_ne_iff.mpr rfl)
      subst x
      apply (tendsto_const_nhds (x:=T l l)).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [T,show l ≤ y from hy.1]
    · rcases lt_or_gt_of_ne htx with h | h
      · apply (tendsto_const_nhds (x:=T x t)).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy
        simp [T,h.le,hy.le]
      · apply (tendsto_const_nhds (x:=T x t)).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
        simp [T,h.not_ge,hy.not_ge]

theorem bm33_interval_mass_pos {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {x y : ℝ} (hl : l ≤ x) (h : x < y) (hu : y ≤ u) :
    0 < F (Ioo x y) := by
  by_contra! hn
  have hz : F ((Ioo x y)ᶜ)ᶜ = 0 := by simpa using (le_antisymm hn bot_le)
  have he := bm38_interval_of_full_closed hF isOpen_Ioo.isClosed_compl hz
  have hmid := he (show (x+y)/2 ∈ Icc l u from ⟨by linarith,by linarith⟩)
  exact hmid ⟨by linarith,by linarith⟩

theorem bm33_cdf_strict {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {x y : ℝ} (hl : l ≤ x) (h : x < y) (hu : y ≤ u) : F.real (Iic x) < F.real (Iio y) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hpos : 0 < F.real (Ioo x y) := ENNReal.toReal_pos (bm33_interval_mass_pos hF hl h hu).ne' (measure_ne_top _ _)
  have he : Iio y = Iic x ∪ Ioo x y := by
    ext t
    change t < y ↔ t ≤ x ∨ (x < t ∧ t < y)
    exact ⟨fun ht => or_iff_not_imp_left.mpr (fun hn => ⟨lt_of_not_ge hn,ht⟩),fun hh => hh.elim (fun h' => h'.trans_lt h) And.right⟩
  have hd : Disjoint (Iic x) (Ioo x y) := Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  rw [he,measureReal_union hd measurableSet_Ioo]
  linarith
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm33_cdf_atom (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [← Set.Iio_insert,← Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm33_reg_pivot {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∃ c ∈ Icc l u, F.real (Iio c) ≤ m ∧ m ≤ F.real (Iic c) ∧ (c = u → m = 1) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hfull := bm_interval_ae hF
  have hL : F.real (Iio l) = 0 := by
    rw [←measureReal_empty (μ:=F)]
    apply measureReal_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun h => (hx.1.not_gt h).elim,fun h => h.elim⟩
  have hU : F.real (Iic u) = 1 := by
    rw [←probReal_univ (μ:=F)]
    apply measureReal_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun _ => trivial,fun _ => hx.2⟩
  by_cases hmlo : m ≤ F.real (Iic l)
  · exact ⟨l,left_mem_Icc.mpr hF.1.le,hL ▸ hm.1,hmlo,fun h => (hF.1.ne h).elim⟩
  · obtain ⟨c,hc,he⟩ := intermediate_value_Icc hF.1.le (bm33_cont_cdf hF)
        (show m ∈ Icc (F.real (Iic l)) (F.real (Iic u)) from ⟨(lt_of_not_ge hmlo).le,hU ▸ hm.2⟩)
    exact ⟨c,hc,he ▸ measureReal_mono Iio_subset_Iic_self,he.symm.le,fun h => he.symm.trans (h ▸ hU)⟩

theorem bm33_reg_pivot_rule {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m c : ℝ} (hc : c ∈ Icc l u) (hlo : F.real (Iio c) ≤ m) (hhi : m ≤ F.real (Iic c)) :
    (∀ x ∈ Icc l u, x < c → cutoffAlloc F m x = 1) ∧
     F.real (Iio c) + F.real {c} * cutoffAlloc F m c = m ∧
    (∀ x ∈ Icc l u, c < x → cutoffAlloc F m x = 0) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro x hx h
    have H : F.real (Iic x) < m := (bm33_cdf_strict hF hx.1 h hc.2).trans_le hlo
    unfold cutoffAlloc
    split_ifs with hatom h'
    · apply min_eq_left
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (ENNReal.toReal_pos hatom.ne' (measure_ne_top _ _))).mpr
      rw [bm33_cdf_atom] at H
      change 1 * F.real {x} ≤ m - F.real (Iio x)
      linarith
    · rfl
    · exact (h' H).elim
  · by_cases h : 0 < F {c}
    · rw [(bm35_pivot_rule (show c ∈ atoms F from h) hlo hhi).2.1]
      have hn : F.real {c} ≠ 0 := (ENNReal.toReal_pos h.ne' (measure_ne_top _ _)).ne'
      field_simp [hn]
      <;> ring
    · have hz : F.real {c}=0 := by rw [measureReal_def,nonpos_iff_eq_zero.mp (le_of_not_gt h)]; rfl
      rw [bm33_cdf_atom,hz,add_zero] at hhi
      simp [hz,hlo.antisymm hhi]
  · intro x hx h
    have H : m < F.real (Iio x) := hhi.trans_lt (bm33_cdf_strict hF hc.1 h hx.2)
    unfold cutoffAlloc
    split_ifs with hatom ht
    · have h' : m ≤ (F (Iio x)).toReal := H.le
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') ENNReal.toReal_nonneg)]
      exact min_eq_right zero_le_one
    · exact False.elim ((H.le.trans (measureReal_mono Iio_subset_Iic_self)).not_gt ht)
    · rfl

theorem bm33_reg_alloc {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m : ℝ} (hm : m ∈ Icc 0 1) : ∫ x,cutoffAlloc F m x ∂F = m := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  obtain ⟨c,hc,hlo,hhi,_⟩ := bm33_reg_pivot hF hm
  obtain ⟨h1,he,h0⟩ := bm33_reg_pivot_rule hF hc hlo hhi
  let L := (Iio c).indicator (fun _ => (1:ℝ))
  let E := ({c}:Set ℝ).indicator (fun _ => cutoffAlloc F m c)
  have hrep : cutoffAlloc F m =ᵐ[F] fun x => L x + E x := by
    filter_upwards [bm_interval_ae hF] with x hx
    rcases lt_trichotomy x c with h | rfl | h
    · simp [h1 x hx h,L,E,h,h.ne]
    · simp [L,E]
    · simp [h0 x hx h,L,E,h.not_gt,h.ne']
  rw [integral_congr_ae hrep, integral_add ((integrable_const (1:ℝ)).indicator measurableSet_Iio)
        ((integrable_const _).indicator (measurableSet_singleton _))]
  rw [integral_indicator_const (1:ℝ) measurableSet_Iio,integral_indicator_const _ (measurableSet_singleton _)]
  simpa [smul_eq_mul] using he
end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace BilatMatch

theorem bm33_M_integrable {F : Measure ℝ} [IsFiniteMeasure F] {τ z : ℝ → ℝ} (hτ : Integrable τ F)
    (hz : Measurable z) (hb : ∀ x, z x ∈ Icc 0 1) : Integrable (fun x => τ x * z x) F :=
  hτ.mul_bdd hz.aestronglyMeasurable (c:=1) (ae_of_all _ fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2)

theorem bm33_reg_tau {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (α : ℝ) : Integrable (intervalAlphaCost α F l f) F := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hp := (bm38_virtual_premium (α:=α) (q:=fun _ => (1:ℝ)) hF measurable_const (K:=1) (by simp)).1
  simp only [mul_one] at hp
  have hx : Integrable (fun t : ℝ => t) F := by
    apply (integrable_const (|l|+|u|)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [bm_interval_ae hF] with t ht
    change |t| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],by linarith [ht.2, abs_nonneg l,le_abs_self u]⟩
  exact (hp.add (hx.const_mul (1+α))).congr (ae_of_all _ (fun x => by dsimp; ring))

theorem bm33_reg_continuous {F : Measure ℝ} {l u : ℝ} {f τ : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (hτ : Integrable τ F) : Continuous (sellerCost F τ) := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  apply continuous_iff_continuousAt.mpr
  intro m
  have hS (x y : ℝ) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (h : x < y) : F.real (Iic x) < F.real (Iic y) :=
    (bm33_cdf_strict hF hx.1 h hy.2).trans_le (measureReal_mono Iio_subset_Iic_self)
  have hAe : ∀ᵐ x ∂F, 0 < F {x} ∨ F.real (Iic x) ≠ m := by
    by_cases hx : ∃ x ∈ Icc l u, F {x}=0 ∧ F.real (Iic x)=m
    · obtain ⟨x,hx,hz,he⟩ := hx
      have hn : ∀ᵐ t ∂F,t ∉ ({x}:Set ℝ) := by rw [ae_iff]; simpa using hz
      filter_upwards [hn,bm_interval_ae hF] with t ht hd
      right
      intro hh
      rcases lt_or_gt_of_ne (show t ≠ x from ht) with h | h
      · exact (hS t x hd hx h).ne (hh.trans he.symm)
      · exact (hS x t hx hd h).ne (he.trans hh.symm)
    · filter_upwards [bm_interval_ae hF] with t ht
      by_cases ha : 0 < F {t}
      · exact Or.inl ha
      · exact Or.inr (fun he => hx ⟨t,ht,le_antisymm (le_of_not_gt ha) bot_le,he⟩)
  change Tendsto (fun y => ∫ x,τ x*cutoffAlloc F y x ∂F) (𝓝 m) (𝓝 (∫ x,τ x*cutoffAlloc F m x ∂F))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |τ x|) (Eventually.of_forall
    (fun y => (bm33_M_integrable hτ (bm35_cutoff_antitone F y).measurable (bm35_cutoff_bounds F y)).aestronglyMeasurable))
    (Eventually.of_forall fun y => ae_of_all _ fun x => ?_) hτ.abs ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bm35_cutoff_bounds F y x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (bm35_cutoff_bounds F y x).2
  · filter_upwards [hAe] with x hx
    apply tendsto_const_nhds.mul
    rcases hx with h | h
    · simp only [cutoffAlloc,if_pos h]
      exact (show Continuous (fun y : ℝ => min 1 (max 0 ((y-(F (Iio x)).toReal)/(F {x}).toReal))) by fun_prop).continuousAt
    · by_cases ha : 0 < F {x}
      · simp only [cutoffAlloc,if_pos ha]
        exact (show Continuous (fun y : ℝ => min 1 (max 0 ((y-(F (Iio x)).toReal)/(F {x}).toReal))) by fun_prop).continuousAt
      simp only [cutoffAlloc,if_neg ha]
      change (F (Iic x)).toReal ≠ m at h
      rcases lt_or_gt_of_ne h with h | h
      · rw [if_pos h]
        apply tendsto_const_nhds.congr'
        filter_upwards [lt_mem_nhds h] with y hy
        simp [hy]
      · rw [if_neg h.not_gt]
        apply tendsto_const_nhds.congr'
        filter_upwards [gt_mem_nhds h] with y hy
        simp [hy.not_gt]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm33_z_int {F : Measure ℝ} [IsProbabilityMeasure F] {z : ℝ → ℝ}
    (hz : Measurable z) (hb : ∀ x, z x ∈ Icc 0 1) : Integrable z F := by
  apply (integrable_const (1:ℝ)).mono' hz.aestronglyMeasurable
  exact ae_of_all _ fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2

private theorem bm33_eq_one {F : Measure ℝ} [IsProbabilityMeasure F] {z : ℝ → ℝ} (hI : Integrable z F)
    (hb : ∀ x, z x ≤ 1) (hz : ∫ x,z x ∂F = 1) : ∀ᵐ x ∂F, z x = 1 := by
  have hp : (0:ℝ → ℝ) ≤ᵐ[F] fun x => 1-z x := ae_of_all _ fun x => sub_nonneg.mpr (hb x)
  have he : ∫ x,1-z x ∂F = 0 := by rw [integral_sub (integrable_const _) hI,hz]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp ((integrable_const _).sub hI)).mp he] with x hx
  change 1-z x=0 at hx
  linarith

theorem bm33_reg_min {F : Measure ℝ} {l u : ℝ} {f τ : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (hI : Integrable τ F) (hτ : MonotoneOn τ (Ico l u)) {m : ℝ} (hm : m ∈ Icc 0 1)
    (z : ℝ → ℝ) (hz : Measurable z) (hb : ∀ c, z c ∈ Icc 0 1) (he : ∫ c,z c ∂F = m) :
    sellerCost F τ m ≤ ∫ c, τ c * z c ∂F := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  let Z := cutoffAlloc F m
  have hZ : Measurable Z := (bm35_cutoff_antitone F m).measurable
  have hZI := bm33_z_int (F:=F) hZ (bm35_cutoff_bounds F m)
  have hzi := bm33_z_int (F:=F) hz hb
  have hmass : ∫ x,Z x ∂F = m := bm33_reg_alloc hF hm
  by_cases hm1 : m = 1
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [bm33_eq_one hzi (fun x => (hb x).2) (he.trans hm1),
      bm33_eq_one hZI (fun x => (bm35_cutoff_bounds F m x).2) (hmass.trans hm1)] with x hx hZx
    change τ x * Z x = τ x * z x
    rw [hx,hZx]
  obtain ⟨c,hc,hlo,hhi,hcu⟩ := bm33_reg_pivot hF hm
  have hcu' : c ∈ Ico l u := ⟨hc.1, lt_of_le_of_ne hc.2 (fun h => hm1 (hcu h))⟩
  obtain ⟨h1,_,h0⟩ := bm33_reg_pivot_rule hF hc hlo hhi
  have hp : 0 ≤ ∫ x, (τ x-τ c)*(z x-Z x) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [bm38_interval_ae_Ico hF] with x hx
    rcases lt_trichotomy x c with h | rfl | h
    · change 0 ≤ (τ x-τ c)*(z x-cutoffAlloc F m x)
      rw [h1 x ⟨hx.1,hx.2.le⟩ h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hx hcu' h.le)) (sub_nonpos.mpr (hb x).2)
    · simp
    · change 0 ≤ (τ x-τ c)*(z x-cutoffAlloc F m x)
      rw [h0 x ⟨hx.1,hx.2.le⟩ h,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hτ hcu' hx h.le)) (hb x).1
  have hfun : (fun x => (τ x-τ c)*(z x-Z x)) =
    fun x => (τ x*z x-τ x*Z x)-τ c*(z x-Z x) := by funext x; ring
  have hi := bm33_M_integrable hI hz hb
  have hZi := bm33_M_integrable hI hZ (bm35_cutoff_bounds F m)
  rw [hfun, integral_sub (f:=fun x => τ x*z x-τ x*Z x) (g:=fun x => τ c*(z x-Z x)) (hi.sub hZi) ((hzi.sub hZI).const_mul _),
    integral_sub hi hZi,integral_const_mul,integral_sub (f:=z) (g:=Z) hzi hZI,hmass,he,sub_self,mul_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

end BilatMatch
end

section
open MeasureTheory Set BilatMatch

theorem BilatMatch.bm33_direct (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τα c * cutoffAlloc F m c) F ∧
      (∀ c ∈ DS, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τα m ≤ ∫ c, τα c * z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ DS, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τα) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τα) ∧
    (∀ κ : Set ℝ, IsCap DS κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ DS, c ∉ κ → cutoffAlloc F m c = 0) := by
  rcases hF.1 with ⟨hf,hds,ht⟩ | ⟨l,u,f,hr,hds,ht⟩
  · exact bm33_finite α hα F DS τα hF hf
  · subst DS τα
    have : IsProbabilityMeasure F := hr.2.2.1
    let τ := intervalAlphaCost α F l f
    have hi := bm33_reg_tau hr α
    have hm : MonotoneOn τ (Ico l u) := by
      have hall (x : ℝ) (hx : x ∈ Ico l u) : 0 < F (Ici x) := lt_of_lt_of_le
        (bm33_interval_mass_pos hr hx.1 hx.2 (le_rfl : u ≤ u))
        (measure_mono (fun _ hy => hy.1.le))
      intro x hx y hy h
      exact hF.2 ⟨⟨hx.1,hx.2.le⟩,hall x hx⟩ ⟨⟨hy.1,hy.2.le⟩,hall y hy⟩ h
    have hI (m : ℝ) := bm33_M_integrable hi (bm35_cutoff_antitone F m).measurable (bm35_cutoff_bounds F m)
    have hmin (m) (h : m ∈ Icc (0:ℝ) 1) := bm33_reg_min hr hi hm h
    exact ⟨fun m h => ⟨hI m,fun c _ => bm35_cutoff_bounds F m c,bm33_reg_alloc hr h,hmin m h⟩,
      fun _ _ _ h _ c _ => bm33_mass_nested F h c,(bm33_reg_continuous hr hi).continuousOn,
      bm33_convex τ (fun m _ => hI m) (fun _ h => bm33_reg_alloc hr h) hmin,
      fun _ hK _ h _ hc hn => bm33_support hK h.2 hc hn⟩
end

section
open Set MeasureTheory
namespace BilatMatch

theorem bm35_direct_realize {n : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin n → ℝ) (hv : StrictMono v)
    (F : Measure ℝ) (DS : Set ℝ) (τ : ℝ → ℝ) (hF : IsAlphaWeaklyRegular α F DS τ)
    (b : {κ : Set ℝ // IsCap DS κ} → Fin n → ℝ)
    (m : {κ : Set ℝ // IsCap DS κ} → Fin n → ℝ) (hmono : Monotone m)
    (hm : ∀ c, m c ∈ massPolytope n (F c.val).toReal ∧ ∀ i, b c i ≤ massLagrangian α v (sellerCost F τ) (m c) i) :
    ∃ z : Set ℝ → ℝ → ℝ → ℝ, IsCapCompatible (Set.range v) DS z ∧
       ∀ κ (hk : IsCap DS κ) (i : Fin n), b ⟨κ,hk⟩ i ≤ typewise α (Set.range v) DS F (z κ) (v i) := by
  classical
  have : IsProbabilityMeasure F := by
    rcases hF.1 with ⟨hf,_,_⟩ | ⟨_,_,_,hf,_,_⟩
    · exact hf.1
    · exact hf.2.2.1
  obtain ⟨hc,hnested,_,_,hsupp⟩ := bm33_direct α hα F DS τ hF
  let z := fun κ x c => if hκ : IsCap DS κ then
      if hx : x ∈ Set.range v then cutoffAlloc F (m ⟨κ,hκ⟩ (Classical.choose hx)) c else 0 else 0
  have he (κ : Set ℝ) (hκ : IsCap DS κ) (i : Fin n) :
      z κ (v i) = cutoffAlloc F (m ⟨κ,hκ⟩ i) := by
    funext x
    have hi : v i ∈ Set.range v := ⟨i,rfl⟩
    simp [z,hκ,hi,hv.injective hi.choose_spec]
  have h01 (κ : {κ : Set ℝ // IsCap DS κ}) (i) : m κ i ∈ Icc (0:ℝ) 1 :=
    ⟨((hm κ).1.1 i).1,((hm κ).1.1 i).2.trans (measureReal_le_one)⟩
  refine ⟨z,?_,?_⟩
  · intro κ hk
    let k : {κ : Set ℝ // IsCap DS κ} := ⟨κ,hk⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro x ⟨i,rfl⟩ c hcd
      rw [he _ hk]
      exact bm35_cutoff_bounds _ _ _
    · rintro x ⟨i,rfl⟩ c hcd hn
      rw [he _ hk]
      exact hsupp κ hk _ ((hm k).1.1 i) c hcd hn
    · rintro c hc x ⟨i,rfl⟩ y ⟨j,rfl⟩ h
      change z κ (v i) c ≤ z κ (v j) c
      rw [he _ hk,he _ hk]
      exact hnested _ _ (h01 k i).1 ((hm k).1.2 (hv.le_iff_le.mp h)) (h01 k j).2 c hc
    · rintro x ⟨i,rfl⟩
      rw [he _ hk]
      exact (bm35_cutoff_antitone _ _).antitoneOn _
    · rintro κ' hk' hsub x ⟨i,rfl⟩ c hcd
      rw [he _ hk,he _ hk']
      exact hnested _ _ (h01 k i).1 (hmono (show k ≤ ⟨κ',hk'⟩ from hsub) i)
        (h01 ⟨κ',hk'⟩ i).2 c hcd
  · intro κ hk i
    let k : {κ : Set ℝ // IsCap DS κ} := ⟨κ,hk⟩
    have hmrow (t : Fin n) : ∫ c, z κ (v t) c ∂F = m k t := by
      rw [he _ hk]
      exact (hc _ (h01 k t)).2.2.1
    have hyrent := bm35_buyer_rent v hv (fun d => ∫ c, z κ d c ∂F) i
    simp only [hmrow] at hyrent
    have hreal : typewise α (range v) DS F (z κ) (v i) = massLagrangian α v (sellerCost F τ) (m k) i := by
      unfold typewise massLagrangian
      rw [hmrow,hyrent,he _ hk]
      have hqmeas := (bm35_cutoff_antitone F (m k i)).measurable
      have hqbd (c) : |cutoffAlloc F (m k i) c| ≤ 1 :=
        (abs_of_nonneg (bm35_cutoff_bounds _ _ _).1).trans_le (bm35_cutoff_bounds _ _ _).2
      rw [bm35_virtual_law hF hqmeas hqbd]
      unfold sellerCost
      ring
    rw [hreal]
    exact (hm k).2 i
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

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

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem bilateral_formula (V C : Measure ℝ) [IsProbabilityMeasure V] [IsProbabilityMeasure C] :
    FB (bilateral V C) = ∫⁻ v, ∫⁻ c, ENNReal.ofReal (v-c) ∂C ∂V := by
  have pV := measurePreserving_eval_infinitePi (fun _ : Unit => V) ()
  have pC := measurePreserving_eval_infinitePi (fun _ : Unit => C) ()
  have mp := pV.prod pC
  let f (x : ℝ × ℝ) := ENNReal.ofReal (x.1-x.2)
  have mf : Measurable f := by dsimp [f]; fun_prop
  unfold FB
  calc
    _ = ∫⁻ x, f (x.1 (),x.2 ()) ∂typeMeasure (bilateral V C) := by
      congr 1; funext θ
      apply le_antisymm
      · apply iSup₂_le; intro M hM
        change M ∈ ({∅, {((),())}} : Set (Set (Unit × Unit))) at hM
        rcases hM with rfl|h
        · simp
        · have eq : M = {((),())} := h
          subst M
          simp [f]
      · apply le_iSup₂_of_le ({((),())} : Set (Unit × Unit)) (by simp [bilateral])
        simp [f]
    _ = ∫⁻ x, f x ∂V.prod C := mp.lintegral_comp mf
    _ = _ := lintegral_prod _ mf.aemeasurable

theorem bm35_fb_cond {α : ℝ} {F : Measure ℝ} {DS : Set ℝ} {τ : ℝ → ℝ}
    (hF : IsAlphaWeaklyRegular α F DS τ) {n : ℕ} (v w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (κ : Set ℝ) (hq : 0 < F κ) :
    (F κ).toReal * (FB (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ))).toReal =
      ∑ i, w i * ∫ c in κ, max (v i - c) 0 ∂F := by
  classical
  have hN : IsNaturalDomain F DS := by
    rcases hF.1 with ⟨hf,hd,_⟩|⟨l,u,f,hr,hd,_⟩
    · exact Or.inl ⟨hf,hd⟩
    · exact Or.inr ⟨l,u,f,hr,hd⟩
  have hp : IsProbabilityMeasure F := by
    rcases hF.1 with ⟨hf,_,_⟩|⟨l,u,f,hr,_,_⟩
    · exact hf.1
    · exact hr.2.2.1
  letI := hp
  letI := (bm38_weights v w hw hw1).1.1
  letI := ProbabilityTheory.cond_isProbabilityMeasure (μ := F) hq.ne'
  obtain ⟨K,hK⟩ := bm38_bounded (bm38_natural_aux hN)
  let p := F κ
  let m (i : Fin n) := ∫⁻ c in κ, ENNReal.ofReal (v i-c) ∂F
  have hm (i) : m i ≠ ⊤ := by
    apply ne_of_lt
    have ha : ∀ᵐ c ∂F.restrict κ, c ∈ Icc (-K) K :=
      ae_mono Measure.restrict_le_self (mem_ae_iff.mpr hK)
    have hu : m i ≤ ∫⁻ _ in κ, ENNReal.ofReal (v i + K) ∂F := by
      apply lintegral_mono_ae
      filter_upwards [ha] with c hc
      exact ENNReal.ofReal_le_ofReal (by linarith [hc.1])
    exact hu.trans_lt (by simp [ENNReal.mul_lt_top])
  have aux (i) : (m i).toReal = ∫ c in κ, max (v i-c) 0 ∂F := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun c : ℝ => max (v i-c) 0) (Filter.Eventually.of_forall fun c => le_max_right _ _) (by fun_prop)]
    simp only [m,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  rw [bilateral_formula]
  unfold finiteLaw
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_dirac,ProbabilityTheory.cond]
  let k (i : Fin n) := ENNReal.ofReal (w i) * (p⁻¹ * m i)
  change p.toReal * (∑ i, k i).toReal = _
  have pi : p⁻¹ ≠ ⊤ := by simp [p,hq.ne']
  have hpi : p.toReal ≠ 0 := (ENNReal.toReal_pos hq.ne' (measure_ne_top F κ)).ne'
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top pi (hm i))),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [k,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hw i).le,ENNReal.toReal_inv,aux]
  field_simp
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_cond_finite {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ} (hp : 0<F K) :
    IsFiniteSupport (cond F K) := by
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨D,hD⟩ := hf.2
  refine ⟨cond_isProbabilityMeasure hp.ne',D,?_⟩
  rw [cond_apply' D.measurableSet.compl F]
  rw [measure_mono_null inter_subset_right hD,mul_zero]

theorem bm34_cond_atoms {F : Measure ℝ} [IsFiniteMeasure F] {K : Set ℝ} (hp : 0<F K) :
    atoms (cond F K) = atoms F ∩ K := by
  ext x
  change 0 < cond F K {x} ↔ (0 < F {x} ∧ x ∈ K)
  rw [cond_apply' (measurableSet_singleton x) F]
  by_cases hx : x ∈ K
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx)]
    simp [hx,ENNReal.inv_pos.mpr (measure_ne_top _ _)]
  · rw [Set.inter_singleton_eq_empty.mpr hx]
    simp [hx]

theorem bm34_cond_vcost {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ}
    (hK : IsCap (atoms F) K) (hp : 0<F K) {x : ℝ} (hx : x ∈ K) :
    virtualCost (cond F K) x = virtualCost F x := by
  classical
  have : IsProbabilityMeasure F := hf.1
  have hat := bm34_cond_atoms hp
  have hlow : {y | y ∈ atoms (cond F K) ∧ y < x} = {y | y ∈ atoms F ∧ y < x} := by
    rw [hat]
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hK.2 x hx y h.1 h.2.le⟩,h.2⟩⟩
  have hex : (∃ y ∈ atoms (cond F K), y<x) ↔ ∃ y ∈ atoms F,y<x := by
    change Set.Nonempty {y | y ∈ atoms (cond F K) ∧ y < x} ↔ Set.Nonempty {y | y ∈ atoms F ∧ y < x}
    rw [hlow]
  have he : (K ∩ Iio x : Set ℝ) =ᵐ[F] Iio x := by
    filter_upwards [(bm_finite_atoms hf).2] with y hy
    apply propext
    exact ⟨fun h => h.2,fun h => ⟨hK.2 x hx y hy h.le,h⟩⟩
  have heq := measure_congr he
  simp only [virtualCost,hex,hlow]
  split
  · rw [cond_apply' measurableSet_Iio F,cond_apply' (measurableSet_singleton _) F,
        inter_eq_right.mpr (singleton_subset_iff.mpr hx),heq,ENNReal.toReal_mul,ENNReal.toReal_mul,
        ENNReal.toReal_inv]
    have hn : (F K).toReal ≠ 0 := (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'
    by_cases hx0 : (F {x}).toReal = 0
    · simp [hx0]
    · field_simp
  · rfl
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
variable {B S : Type*}

theorem bm_meas_x {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

theorem bm_meas_xB [Countable S] {I : Market B S} (A : Mechanism I) (i : B) : Measurable (A.xB i) :=
  Measurable.tsum (fun j => bm_meas_x A (i,j))

theorem bm_meas_xS [Countable B] {I : Market B S} (A : Mechanism I) (j : S) : Measurable (A.xS j) :=
  Measurable.tsum (fun i => bm_meas_x A (i,j))

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_resample_marginal {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ) :
    MeasurePreserving upd (ν.prod μ) μ := by
  have step := ev.prod (MeasurePreserving.id μ)
  refine ⟨mu,?_⟩
  rw [← step.map_eq,Measure.map_map mu step.measurable]
  exact sel.map_eq

theorem bm38_weighted_interim_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ)
    (fixval : ∀ t θ, eval (upd (t,θ)) = t) (g : ℝ → ℝ) (hg : Measurable g) (q : X → ℝ)
    (hq : Measurable q) (hi : Integrable (fun θ => g (eval θ) * q θ) μ) :
    ∫ θ, g (eval θ) * q θ ∂μ = ∫ t, g t * (∫ θ, q (upd (t,θ)) ∂μ) ∂ν := by
  have h := bm38_resample_marginal eval upd ev mu sel
  let f (x : X) := g (eval x)*q x
  have m : Measurable f := (hg.comp ev.measurable).mul hq
  have hi' := (h.integrable_comp m.aestronglyMeasurable).mpr hi
  change (∫ θ, f θ ∂μ) = _
  calc
    _ = ∫ p, f (upd p) ∂ν.prod μ := by
      conv_lhs => rw [← h.map_eq]
      exact integral_map h.measurable.aemeasurable m.aestronglyMeasurable
    _ = ∫ t, ∫ θ, f (upd (t,θ)) ∂μ ∂ν := integral_prod _ hi'
    _ = _ := by simp_rw [f,fixval,integral_const_mul]

private theorem no_edge {B S : Type*} {I : Market B S} (hI : I.IsValid) (A : Mechanism I) (θ : Profile B S)
    {e : B × S} (he : e ∉ I.edges) : A.x e θ = 0 := by
  have hh : {ω : unitInterval | e ∈ A.alloc θ ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω h => he ((hI.family_matching _ (A.alloc_mem θ ω)).1 h)
  simp [Mechanism.x,hh]
open Classical in
theorem bm38_weight_split {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (hI : I.IsValid)
    (A : Mechanism I) (θ : Profile B S) (b : B → ℝ) (s : S → ℝ) :
    ∑ e : I.edges, (b e.1.1 - s e.1.2)*A.x e θ = (∑ i, b i * A.xB i θ) - ∑ j, s j * A.xS j θ := by
  classical
  let f (e : B × S) := (b e.1-s e.2)*A.x e θ
  have sub : Function.support f ⊆ I.edges := by
    intro e h
    by_contra hn
    exact h (by simp [f,no_edge hI A θ hn])
  calc
    _ = ∑ e : B × S, f e := by
      simpa only [tsum_fintype] using (tsum_subtype_eq_of_support_subset sub)
    _ = _ := by
      simp only [f,sub_mul,Fintype.sum_prod_type,Finset.sum_sub_distrib,Mechanism.xB,Mechanism.xS,
        tsum_fintype,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => s j * A.x (i,j) θ)]

open Classical in
theorem bm38_weight_interim {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (gB : B → ℝ → ℝ) (gS : S → ℝ → ℝ) (mb : ∀ i, Measurable (gB i)) (ms : ∀ j, Measurable (gS j))
    (ib : ∀ i, Integrable (gB i) (I.buyerLaw i)) (is : ∀ j, Integrable (gS j) (I.sellerLaw j)) :
    Integrable (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) (typeMeasure I) ∧
    (∫ θ : Profile B S, ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ ∂typeMeasure I) =
    (∑ i, ∫ t, gB i t * A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, gS j t * A.interimXS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have margB (i) : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
  have margS (j) : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
  have bound (e) (θ) : ‖A.x e θ‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A.x e θ from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hb (i) : Integrable (fun θ : Profile B S => gB i (θ.1 i)*A.xB i θ) (typeMeasure I) := by
    simp_rw [Mechanism.xB,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro j _
    apply (((margB i).integrable_comp (mb i).aestronglyMeasurable).mpr (ib i)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have hs (j) : Integrable (fun θ : Profile B S => gS j (θ.2 j)*A.xS j θ) (typeMeasure I) := by
    simp_rw [Mechanism.xS,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro i _
    apply (((margS j).integrable_comp (ms j).aestronglyMeasurable).mpr (is j)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have eq : (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) =
      fun θ => (∑ i, gB i (θ.1 i)*A.xB i θ) - ∑ j, gS j (θ.2 j)*A.xS j θ :=
    funext fun θ => bm38_weight_split hI A θ (fun i => gB i (θ.1 i)) (fun j => gS j (θ.2 j))
  rw [eq]
  have h1 := integrable_finsetSum Finset.univ (fun i _ => hb i)
  have h2 := integrable_finsetSum Finset.univ (fun j _ => hs j)
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,integral_finsetSum _ (fun i _ => hb i),integral_finsetSum _ (fun j _ => hs j)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply bm38_weighted_interim_one _ (fun p => updateBuyer p.2 i p.1) (margB i) _ (bm_resampleB I hI i)
      _ _ (mb i) _ (bm_meas_xB A i) (hb i)
    · unfold updateBuyer; fun_prop
    · intro t θ; simp [updateBuyer]
  · apply Finset.sum_congr rfl
    intro j _
    apply bm38_weighted_interim_one _ (fun p => updateSeller p.2 j p.1) (margS j) _ (bm_resampleS I hI j)
      _ _ (ms j) _ (bm_meas_xS A j) (hs j)
    · unfold updateSeller; fun_prop
    · intro t θ; simp [updateSeller]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_rev_marginal {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (ha : A.Admissible) :
    A.Rev = (∑ i, ∫ t, A.interimPayB i t ∂I.buyerLaw i) + ∑ j, ∫ t, A.interimPayS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  rw [bm6_rev_interim I hI A ha]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have upd : Measurable (fun p : ℝ × Profile B S => updateBuyer p.2 i p.1) := by unfold updateBuyer; fun_prop
    have mf : StronglyMeasurable (A.interimPayB i) :=
      ((A.pay_meas (.inl i)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
  · apply Finset.sum_congr rfl
    intro j _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have upd : Measurable (fun p : ℝ × Profile B S => updateSeller p.2 j p.1) := by unfold updateSeller; fun_prop
    have mf : StronglyMeasurable (A.interimPayS j) :=
      ((A.pay_meas (.inr j)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm38_prob_type (hI : I.IsValid) : IsProbabilityMeasure (typeMeasure I) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  unfold typeMeasure
  infer_instance

theorem bm38_x_abs (A : Mechanism I) (e : B × S) (θ : Profile B S) : |A.x e θ| ≤ 1 := by
  unfold Mechanism.x
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)

theorem bm38_xB_abs (A : Mechanism I) (i : B) (θ : Profile B S) : |A.xB i θ| ≤ Fintype.card S := by
  simp only [Mechanism.xB,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun j _ => bm38_x_abs A (i,j) θ))

theorem bm38_xS_abs (A : Mechanism I) (j : S) (θ : Profile B S) : |A.xS j θ| ≤ Fintype.card B := by
  simp only [Mechanism.xS,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bm38_x_abs A (i,j) θ))

theorem bm38_interimB_meas (A : Mechanism I) (hI : I.IsValid) (i : B) : Measurable (A.interimXB i) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateBuyer p.2 i p.1 := by
    unfold updateBuyer
    fun_prop
  exact ((bm_meas_xB A i).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimS_meas (A : Mechanism I) (hI : I.IsValid) (j : S) : Measurable (A.interimXS j) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateSeller p.2 j p.1 := by
    unfold updateSeller
    fun_prop
  exact ((bm_meas_xS A j).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimB_abs (A : Mechanism I) (hI : I.IsValid) (i : B) (t : ℝ) :
    |A.interimXB i t| ≤ Fintype.card S := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXB,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xB i (updateBuyer θ i t))
      (ae_of_all _ fun θ => bm38_xB_abs A i _)

theorem bm38_interimS_abs (A : Mechanism I) (hI : I.IsValid) (j : S) (t : ℝ) :
    |A.interimXS j t| ≤ Fintype.card B := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXS,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xS j (updateSeller θ j t))
      (ae_of_all _ fun θ => bm38_xS_abs A j _)

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm38_int_pay (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) :
    (∀ i, Integrable (A.interimPayB i) (I.buyerLaw i)) ∧ ∀ j, Integrable (A.interimPayS j) (I.sellerLaw j) := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hi (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure I) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono ?_) ha.1⟩
    intro θ; change ‖A.pay θ u‖ₑ ≤ ∑' z, ENNReal.ofReal |A.pay θ z|
    simp_rw [← Real.enorm_eq_ofReal_abs]; exact ENNReal.le_tsum u
  constructor
  · intro i
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have hp := bm38_resample_marginal _ (fun p => updateBuyer p.2 i p.1) ev
      (by unfold updateBuyer; fun_prop) (bm_resampleB I hI i)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inl i))).integral_prod_left
  · intro j
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have hp := bm38_resample_marginal _ (fun p => updateSeller p.2 j p.1) ev
      (by unfold updateSeller; fun_prop) (bm_resampleS I hI j)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inr j))).integral_prod_left

theorem bm38_lag_account (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) (α : ℝ)
    (ib : ∀ i, Integrable (fun t : ℝ => t) (I.buyerLaw i)) (is : ∀ j, Integrable (fun t : ℝ => t) (I.sellerLaw j)) :
    A.GFT + α*A.Rev = (∑ i, ∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) +
      ∑ j, ∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j := by
  classical
  obtain ⟨pb,ps⟩ := bm38_int_pay hI A ha
  have hb (i) : Integrable (fun t => t*A.interimXB i t) (I.buyerLaw i) :=
    (ib i).mul_bdd (bm38_interimB_meas A hI i).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimB_abs A hI i t)
  have hs (j) : Integrable (fun t => t*A.interimXS j t) (I.sellerLaw j) :=
    (is j).mul_bdd (bm38_interimS_meas A hI j).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimS_abs A hI j t)
  have g := (bm38_weight_interim I hI A (fun _ t => t) (fun _ t => t) (fun _ => measurable_id) (fun _ => measurable_id) ib is).2
  have g' : A.GFT = (∑ i, ∫ t, t*A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, t*A.interimXS j t ∂I.sellerLaw j := by simpa only [Mechanism.GFT,Mechanism.gftIntegrand,tsum_fintype] using g
  have bb i : (∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) =
      (∫ t, t*A.interimXB i t ∂I.buyerLaw i) + α*∫ t, A.interimPayB i t ∂I.buyerLaw i := by
    rw [integral_add (hb i) ((pb i).const_mul α), integral_const_mul]
  have ss j : (∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j) =
      -(∫ t, t*A.interimXS j t ∂I.sellerLaw j) + α*∫ t, A.interimPayS j t ∂I.sellerLaw j := by
    rw [integral_add (f := fun t => -(t*A.interimXS j t)) (g := fun t => α*A.interimPayS j t) (hs j).neg ((ps j).const_mul α),
      integral_neg, integral_const_mul]
  rw [g',bm38_rev_marginal I hI A ha]
  simp only [bb,ss,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring
end BilatMatch
end

section
open Set MeasureTheory ProbabilityTheory
namespace BilatMatch

theorem bm34_valid (V C : Measure ℝ) [IsProbabilityMeasure V] [IsProbabilityMeasure C] :
    (bilateral V C).IsValid := by
  classical
  constructor
  · intro M hM
    refine ⟨fun e _ => Subsingleton.elim _ _,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · exact ⟨∅,Or.inl rfl⟩
  · intro M hM M' hsub
    by_cases h : M' = ∅
    · exact Or.inl h
    · right
      obtain ⟨e,he⟩ := Set.nonempty_iff_ne_empty.mpr h
      ext t
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ => (Subsingleton.elim e t) ▸ he⟩
  · intro _; assumption
  · intro _; assumption

noncomputable def bm34_Q {V C : Measure ℝ} (A : Mechanism (bilateral V C)) (v c : ℝ) : ℝ :=
  A.x ((),()) (fun _ => v,fun _ => c)

theorem bm34_rows {V C : Measure ℝ} [IsProbabilityMeasure V] [IsProbabilityMeasure C]
    (A : Mechanism (bilateral V C)) :
    (∀ v, Measurable (bm34_Q A v)) ∧ (∀ c, Measurable (fun v => bm34_Q A v c)) ∧
    (∀ v c, bm34_Q A v c ∈ Icc (0:ℝ) 1) ∧
    (∀ v, A.interimXB () v = ∫ c,bm34_Q A v c ∂C) ∧
      ∀ c, A.interimXS () c = ∫ v,bm34_Q A v c ∂V := by
  letI : ∀ i, IsProbabilityMeasure ((bilateral V C).buyerLaw i) := fun _ => (inferInstance : IsProbabilityMeasure V)
  letI : ∀ i, IsProbabilityMeasure ((bilateral V C).sellerLaw i) := fun _ => (inferInstance : IsProbabilityMeasure C)
  have hqm : Measurable (fun p : ℝ × ℝ => bm34_Q A p.1 p.2) :=
    (bm_meas_x A ((),())).comp (by fun_prop)
  have hb (v : ℝ) : Measurable (bm34_Q A v) := hqm.comp measurable_prodMk_left
  have hs (c : ℝ) : Measurable (fun v => bm34_Q A v c) := hqm.comp measurable_prodMk_right
  have hQ (v c) : bm34_Q A v c ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,(le_abs_self _).trans (bm38_x_abs A _ _)⟩
  refine ⟨hb,hs,hQ,?_,?_⟩
  · intro v
    let f := fun θ : Profile Unit Unit => θ.2 ()
    have mp : MeasurePreserving f (typeMeasure (bilateral V C)) C :=
      (measurePreserving_eval_infinitePi (fun _ : Unit => C) ()).comp measurePreserving_snd
    have he (θ : Profile Unit Unit) : updateBuyer θ () v = (fun _ => v,fun _ => f θ) := by
      apply Prod.ext <;> funext x <;> cases x <;> simp [updateBuyer,f]
    unfold Mechanism.interimXB
    simp [he,Mechanism.xB,tsum_fintype]
    change ∫ θ,bm34_Q A v (f θ) ∂typeMeasure (bilateral V C) = _
    exact (integral_map mp.measurable.aemeasurable (hb v).aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ c,bm34_Q A v c ∂μ) mp.map_eq)
  · intro c
    let f := fun θ : Profile Unit Unit => θ.1 ()
    have mp : MeasurePreserving f (typeMeasure (bilateral V C)) V :=
      (measurePreserving_eval_infinitePi (fun _ : Unit => V) ()).comp measurePreserving_fst
    have he (θ : Profile Unit Unit) : updateSeller θ () c = (fun _ => f θ,fun _ => c) := by
      apply Prod.ext <;> funext x <;> cases x <;> simp [updateSeller,f]
    unfold Mechanism.interimXS
    simp [he,Mechanism.xS,tsum_fintype]
    change ∫ θ,bm34_Q A (f θ) c ∂typeMeasure (bilateral V C) = _
    exact (integral_map mp.measurable.aemeasurable (hs c).aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ v,bm34_Q A v c ∂μ) mp.map_eq)

theorem bm34_weights {n : ℕ} (v w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (g : ℝ → ℝ) :
    ∫ x,g x ∂finiteLaw v w = ∑ i,w i*g (v i) := by
  classical
  unfold finiteLaw
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i).le,smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem bm34_scale {F : Measure ℝ} [IsFiniteMeasure F] {K : Set ℝ} (hp : 0<F K) (g : ℝ → ℝ) :
    (F K).toReal * (∫ x,g x ∂cond F K) = ∫ x in K,g x ∂F := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne',one_mul]
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_row_cost {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ}
    (hK : IsCap (atoms F) K) (hp : 0<F K) (τ z : ℝ → ℝ) (hτ : MonotoneOn τ (atoms F))
    (hz : ∀ c,z c ∈ Icc 0 1) :
    let C := ProbabilityTheory.cond F K
    let m := (F K).toReal * ∫ c,z c ∂C
    m ∈ Icc 0 (F K).toReal ∧ sellerCost F τ m ≤ (F K).toReal * ∫ c,τ c*z c ∂C := by
  classical
  have : IsProbabilityMeasure F := hf.1
  let C := ProbabilityTheory.cond F K
  have hc : IsFiniteSupport C := bm34_cond_finite hf hp
  have : IsProbabilityMeasure C := hc.1
  let m := (F K).toReal * ∫ c,z c ∂C
  have hi : (∫ c,z c ∂C) ≤ 1 := by
    calc ∫ c,z c ∂C ≤ ∫ _,(1:ℝ) ∂C := integral_mono (bm33_finite_integrable hc _) (integrable_const _)
          (fun x => (hz x).2)
         _ = _ := by simp
  have hab : m ∈ Icc 0 (F K).toReal :=
    ⟨mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun c => (hz c).1)),
     mul_le_of_le_one_right ENNReal.toReal_nonneg hi⟩
  have hKm : MeasurableSet K := ((bm_finite_atoms hf).1.subset hK.1).measurableSet
  let Z := K.indicator z
  have hZ (c) : Z c ∈ Icc 0 1 := by by_cases h : c ∈ K <;> simp [Z,h,hz c]
  have hm : ∫ c,Z c ∂F = m := by
    exact (integral_indicator hKm).trans (bm34_scale hp z).symm
  have HH := bm33_finite_min hf τ hτ (show m ∈ Icc 0 1 from ⟨hab.1,hab.2.trans measureReal_le_one⟩)
       Z (fun c _ => hZ c) hm
  refine ⟨hab,HH.trans_eq ?_⟩
  rw [bm34_scale hp]
  have he : (fun x => τ x*Z x) = K.indicator (fun x => τ x*z x) := by funext x; by_cases h : x ∈ K <;> simp [Z,h]
  rw [he,integral_indicator hKm]

theorem bm34_vcost_transport {F : Measure ℝ} (hf : IsFiniteSupport F) {K : Set ℝ}
    (hK : IsCap (atoms F) K) (hp : 0<F K) (α : ℝ) (z : ℝ → ℝ) :
    ∫ c,alphaVirtualCost α (cond F K) c * z c ∂cond F K = ∫ c,alphaVirtualCost α F c * z c ∂cond F K := by
  have : IsProbabilityMeasure F := hf.1
  have he := (bm_finite_atoms (bm34_cond_finite hf hp)).2
  rw [bm34_cond_atoms hp] at he
  apply integral_congr_ae
  filter_upwards [he] with c hc
  simp only [alphaVirtualCost,bm34_cond_vcost hf hK hp hc.2]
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
open MeasureTheory Set
namespace BilatMatch

theorem bm34_buyer_env {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) {α : ℝ} (ha : 0 ≤ α)
    (Q P : ℝ → ℝ) (hic : ∀ x r : ℝ,x*Q r-P r ≤ x*Q x-P x) (hir : ∀ x : ℝ,0 ≤ x*Q x-P x)
    (i : Fin n) :
    v i*Q (v i) + α*P (v i) ≤ (1+α)*v i*Q (v i) -
        α*∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*Q (v t) := by
  have hu := bm6_buyer_rent_le (range v) (finite_range v) Q (fun x => x*Q x-P x)
    (fun x _ => hir x) (fun x _ r _ _ => by linarith [hic x r]) (v i) (mem_range_self i)
  rw [bm35_buyer_rent v hv] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu ha]

theorem bm34_seller_env {C : Measure ℝ} (hf : IsFiniteSupport C) {α : ℝ} (ha : 0 ≤ α)
    (Q P : ℝ → ℝ) (hic : ∀ x r : ℝ,-(x*Q r)-P r ≤ -(x*Q x)-P x) (hir : ∀ x : ℝ,0 ≤ -(x*Q x)-P x) :
    ∫ c,-(c*Q c) + α*P c ∂C ≤ -(∫ c,alphaVirtualCost α C c * Q c ∂C) := by
  have : IsProbabilityMeasure C := hf.1
  rw [←bm35_finite_seller_virtual hf α Q,←integral_neg]
  apply integral_mono_ae (bm33_finite_integrable hf _) (bm33_finite_integrable hf _)
  filter_upwards [(bm_finite_atoms hf).2] with c hc
  have hu := bm6_seller_rent_le (atoms C) (bm_finite_atoms hf).1 Q (fun x => -(x*Q x)-P x)
    (fun x _ => hir x) (fun x _ r _ _ => by linarith [hic x r]) c hc
  nlinarith [mul_le_mul_of_nonneg_left hu ha]
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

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

end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_A_bound {α : ℝ} (ha : 0 ≤ α) {F : Measure ℝ} (hf : IsFiniteSupport F)
    (hτ : MonotoneOn (alphaVirtualCost α F) (atoms F)) {K : Set ℝ} (hK : IsCap (atoms F) K) (hp : 0<F K)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ i,0 < w i) (hw1 : ∑ i,w i=1)
    (A : Mechanism (bilateral (finiteLaw v w) (cond F K))) (had : A.Admissible)
    (hic : A.IsBICOn (wholeLine Unit Unit)) (hir : A.IsIIROn (wholeLine Unit Unit)) :
    ∃ m ∈ massPolytope n (F K).toReal,
      (F K).toReal * (A.GFT + α*A.Rev) ≤ ∑ i,w i*massLagrangian α v (sellerCost F (alphaVirtualCost α F)) m i := by
  classical
  have : IsProbabilityMeasure F := hf.1
  let V := finiteLaw v w
  let C := cond F K
  let J := bilateral V C
  have hV : IsFiniteSupport V := (bm38_weights v w hw hw1).1
  have hC : IsFiniteSupport C := bm34_cond_finite hf hp
  have : IsProbabilityMeasure V := hV.1
  have : IsProbabilityMeasure C := hC.1
  have hJ : J.IsValid := bm34_valid V C
  let q := (F K).toReal
  let τ := alphaVirtualCost α F
  let XB := A.interimXB ()
  let XS := A.interimXS ()
  let PB := A.interimPayB ()
  let PS := A.interimPayS ()
  let Q := bm34_Q A
  let m (i : Fin n) := q*XB (v i)
  obtain ⟨hbm,hsm,hQ,hB,hS⟩ := bm34_rows (V:=V) (C:=C) A
  have hRC (i : Fin n) : m i ∈ Icc 0 q ∧ sellerCost F τ (m i) ≤ q*(∫ c,τ c*Q (v i) c ∂C) := by
    simpa only [m,XB,hB] using bm34_row_cost hf hK hp τ (Q (v i)) hτ (hQ _)
  have hmon := bm_ic_monoB A (wholeLine Unit Unit) hic ()
  refine ⟨m,⟨fun i => (hRC i).1, fun i j hij => mul_le_mul_of_nonneg_left (hmon trivial trivial (hv.monotone hij)) ENNReal.toReal_nonneg⟩,?_⟩
  have hac := bm38_lag_account hJ A had α (fun _ => bm33_finite_integrable hV _) (fun _ => bm33_finite_integrable hC _)
  change A.GFT + α*A.Rev = (∑ _ : Unit, ∫ t,t*XB t+α*PB t ∂V) + ∑ _ : Unit, ∫ t,-(t*XS t)+α*PS t ∂C at hac
  simp only [Fintype.sum_unique] at hac
  have hbuyer (i : Fin n) := bm34_buyer_env v hv ha XB PB (fun a b => hic.1 () a trivial b trivial)
    (fun a => hir.1 () a trivial) i
  have hSeller := bm34_seller_env hC ha XS PS (fun a b => hic.2 () a trivial b trivial) (fun a => hir.2 () a trivial)
  rw [bm34_vcost_transport hf hK hp] at hSeller
  have hSI : (∫ c,τ c*XS c ∂C) = ∑ i,w i*∫ c,τ c*Q (v i) c ∂C := by
    have H (c) : τ c*XS c = ∑ i, w i*(τ c*Q (v i) c) := by
      dsimp only [XS]
      rw [hS,bm34_weights v w hw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [Q]; ring
    simp_rw [H]
    rw [integral_finsetSum _ (fun _ _ => bm33_finite_integrable hC _)]
    simp only [integral_const_mul]
  change (∫ t,-(t*XS t)+α*PS t ∂C) ≤ -(∫ c,τ c*XS c ∂C) at hSeller
  rw [hSI] at hSeller
  rw [hac,bm34_weights v w hw]
  have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hSeller
    (∑ i,w i*(v i * XB (v i)+α*PB (v i)))) (show 0 ≤ q from ENNReal.toReal_nonneg)
  apply hstep.trans
  rw [mul_add,mul_neg,Finset.mul_sum,Finset.mul_sum,← sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hB' := mul_le_mul_of_nonneg_left (hbuyer i) (show 0≤q from ENNReal.toReal_nonneg)
  have hT := sub_le_sub hB' (hRC i).2
  have hweight := mul_le_mul_of_nonneg_left hT (hw i).le
  convert hweight using 1
  · ring
  · have hs : (∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*m t) =
        q * ∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*XB (v t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [m]; ring
    rw [massLagrangian,hs]
    dsimp only [m]
    ring
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch
private theorem bm34_compact {n : ℕ} (q : ℝ) : IsCompact (massPolytope n q) := by
  have he : massPolytope n q = Set.Icc (0 : Fin n → ℝ) (fun _ => q) ∩ {m | Monotone m} := by
    ext m
    change ((∀i, 0 ≤ m i ∧ m i ≤ q) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨h,hm⟩ => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,hm⟩,
      fun ⟨⟨hl,hu⟩,hm⟩ => ⟨fun i => ⟨hl i,hu i⟩,hm⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right isClosed_monotone

theorem bm34_upper_finite (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) (hf : IsFiniteSupport F) (κ : Set ℝ) (hκ : IsCap DS κ) (hpos : 0 < F κ)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ ℓ, 0 < w ℓ)
    (hw1 : ∑ ℓ,w ℓ=1) :
    ∃ m ∈ massPolytope n (F κ).toReal,
      (∀ m' ∈ massPolytope n (F κ).toReal, ∑ i,w i*massLagrangian α v (sellerCost F τα) m' i ≤
        ∑ i,w i*massLagrangian α v (sellerCost F τα) m i) ∧
      ((F κ).toReal : EReal) * Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ)) α ≤
        ((∑ i,w i*massLagrangian α v (sellerCost F τα) m i : ℝ) : EReal) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  rcases hF.1 with ⟨_,rfl,rfl⟩ | ⟨a,b,f,hr,_⟩
  swap
  · exact (bm_not_regular_finite hf hr).elim
  let τ := alphaVirtualCost α F
  let q := (F κ).toReal
  have hq : 0 < q := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have ht : MonotoneOn τ (atoms F) := by
    have hall (x : ℝ) (hx : x ∈ atoms F) : 0 < F (Ici x) := lt_of_lt_of_le hx
      (measure_mono (singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    exact fun x hx y hy h => hF.2 ⟨hx,hall x hx⟩ ⟨hy,hall y hy⟩ h
  let L := fun m : Fin n → ℝ => ∑ i,w i*massLagrangian α v (sellerCost F τ) m i
  have hC := bm33_finite_continuous hf τ
  have hL : Continuous L := by
    dsimp only [L,massLagrangian]
    fun_prop
  have hn : (massPolytope n q).Nonempty := ⟨fun _ => 0,⟨fun _ => ⟨le_rfl,hq.le⟩,monotone_const⟩⟩
  obtain ⟨m,hm,hmax⟩ := (bm34_compact q).exists_isMaxOn hn hL.continuousOn
  refine ⟨m,hm,fun _ h => hmax h,?_⟩
  have hb : Valpha (bilateral (finiteLaw v w) (cond F κ)) α ≤ ((L m/q:ℝ):EReal) := by
    apply iSup₂_le
    rintro A ⟨had,hic,hir⟩
    apply EReal.coe_le_coe_iff.mpr
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    obtain ⟨z,hz,h⟩ := bm34_A_bound hα hf ht hκ hpos v hv w hw hw1 A had hic hir
    exact h.trans (hmax hz)
  have hh := mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr hq.le)
  rw [←EReal.coe_mul] at hh
  have he : q*(L m/q) = L m := by field_simp
  rwa [he] at hh
end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace BilatMatch

theorem bm38_seller_IC_envelope {l u : ℝ} (hlu : l < u) {U q : ℝ → ℝ}
    {K : ℝ≥0} (hK : ∀ x ∈ Icc l u, |q x| ≤ K)
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, U r + (r-t) * q r ≤ U t)
    {c : ℝ} (hc : c ∈ Icc l u) :
    U c = U u + sellerRent (Icc l u) q c := by
  have diffBound {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
      U x - U y ≤ K * |x-y| := by
    have h := hic y hy x hx
    have h' := neg_le_abs ((x-y)*q x)
    rw [abs_mul] at h'
    have h'' := mul_le_mul_of_nonneg_left (hK x hx) (abs_nonneg (x-y))
    linarith [mul_comm (K : ℝ) |x-y|]
  have hlip : LipschitzOnWith K U (uIcc c u) := by
    rw [uIcc_of_le hc.2, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    have hx' : x ∈ Icc l u := ⟨hc.1.trans hx.1,hx.2⟩
    have hy' : y ∈ Icc l u := ⟨hc.1.trans hy.1,hy.2⟩
    refine abs_le.mpr ⟨?_,diffBound hx' hy'⟩
    have h := diffBound hy' hx'
    rw [abs_sub_comm y x] at h
    linarith
  have hac := hlip.absolutelyContinuousOnInterval
  have he : ∫ t in c..u, deriv U t = ∫ t in c..u, -q t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hac.ae_differentiableAt, volume.ae_ne u] with x hd hxu hx
    rw [uIoc_of_le hc.2] at hx
    have hxd : x ∈ Icc l u := ⟨hc.1.trans hx.1.le,hx.2⟩
    have hh : DifferentiableAt ℝ U x := hd (by simpa [uIcc_of_le hc.2] using (show x ∈ Icc c u from ⟨hx.1.le,hx.2⟩))
    have hmin : IsLocalMin (fun y => U y + y * q x) x := by
      filter_upwards [Icc_mem_nhds (hc.1.trans_lt hx.1) (lt_of_le_of_ne hx.2 hxu)] with y hy
      linarith [hic y hy x hxd]
    have hd' := hh.hasDerivAt.add ((hasDerivAt_id x).mul_const (q x))
    have h0 := hmin.deriv_eq_zero
    have heq : deriv (fun y => U y + y * q x) x = deriv U x + 1 * q x := hd'.deriv
    linarith
  have hs := hac.integral_deriv_eq_sub
  rw [he, intervalIntegral.integral_neg] at hs
  rw [sellerRent, if_neg (Icc_infinite hlu).not_finite, csSup_Icc hlu.le]
  linarith
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
open scoped NNReal
namespace BilatMatch

theorem bm34_cap_meas {l u : ℝ} {K : Set ℝ} (h : IsCap (Icc l u) K) : MeasurableSet K := by
  have ho : K.OrdConnected := ⟨fun a ha b hb x hx => h.2 b hb x
    ⟨(h.1 ha).1.trans hx.1,hx.2.trans (h.1 hb).2⟩ hx.2⟩
  exact ho.measurableSet

theorem bm34_int_cond {F : Measure ℝ} [IsFiniteMeasure F] {K : Set ℝ} (hp : 0<F K)
    {g : ℝ → ℝ} (hi : Integrable g F) : Integrable g (ProbabilityTheory.cond F K) :=
  hi.restrict.smul_measure (by simpa using hp.ne')

theorem bm34_id_reg {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f) :
    Integrable (fun x => x) F := by
  have : IsProbabilityMeasure F := hr.2.2.1
  apply (integrable_const (|l|+|u|)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [bm_interval_ae hr] with t ht
  change |t| ≤ |l|+|u|
  exact abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],by linarith [ht.2,abs_nonneg l,le_abs_self u]⟩

theorem bm34_gate_reg {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f) {α : ℝ}
    (ha : 0 ≤ α) (hreg : IsAlphaWeaklyRegular α F (Icc l u) (intervalAlphaCost α F l f))
    {K : Set ℝ} (hK : IsCap (Icc l u) K) (hp : 0<F K) (Q P : ℝ → ℝ) (hQ : Measurable Q)
    (hb : ∀ t,Q t ∈ Icc 0 1) (hP : Integrable P (cond F K))
    (hic : ∀ x r : ℝ,-(x*Q r)-P r ≤ -(x*Q x)-P x) (hir : ∀ x : ℝ,0 ≤ -(x*Q x)-P x) :
    (∫ t,-(t*Q t)+α*P t ∂cond F K) ≤ -(∫ t,intervalAlphaCost α F l f t*Q t ∂cond F K) := by
  classical
  have : IsProbabilityMeasure F := hr.2.2.1
  let C := cond F K
  have : IsProbabilityMeasure C := cond_isProbabilityMeasure hp.ne'
  let τ := intervalAlphaCost α F l f
  let Z := K.indicator Q
  have hKm := bm34_cap_meas hK
  have hZ : Measurable Z := hQ.indicator hKm
  have hZi (t) : Z t ∈ Icc 0 1 := by by_cases h : t ∈ K <;> simp [Z,h,hb t]
  have hQ' (t) : |Q t|≤1 := (abs_of_nonneg (hb t).1).trans_le (hb t).2
  have hZ' (t) : |Z t|≤1 := (abs_of_nonneg (hZi t).1).trans_le (hZi t).2
  let g := fun x => -(x*Q x)+α*P x
  have hgi : Integrable g C := ((bm33_M_integrable (bm34_int_cond hp (bm34_id_reg hr)) hQ hb).neg).add (hP.const_mul α)
  have hg : Integrable (K.indicator g) F := (integrable_indicator_iff hKm).mpr
    ((integrable_smul_measure (show (F K)⁻¹ ≠ 0 by simp) (show (F K)⁻¹ ≠ ⊤ by simpa using hp.ne')).mp hgi)
  have hgbase := bm33_M_integrable (bm34_id_reg hr) hZ hZi
  have hgrent := (bm38_expected_interval_rent hr.1 (bm_interval_ae hr) hZ zero_le_one hZ').1
  let rent := sellerRent (Icc l u) Z
  have hgn : Integrable (fun t => -((1+α)*t*Z t+α*rent t)) F := by
    have H := ((hgbase.const_mul (1+α)).add (hgrent.const_mul α)).neg
    exact H.congr (ae_of_all _ fun t => by dsimp only [Pi.neg_apply,Pi.add_apply,rent]; ring)
  have hmain : ∫ t,K.indicator g t ∂F ≤ ∫ t,-((1+α)*t*Z t+α*rent t) ∂F := by
    apply integral_mono_ae hg hgn
    filter_upwards [bm_interval_ae hr] with t ht
    change K.indicator g t ≤ -((1+α)*t*Z t+α*rent t)
    have hR (H : ℝ → ℝ): sellerRent (Icc l u) H t = ∫ x in t..u,H x := by
      rw [sellerRent,if_neg (Icc_infinite hr.1).not_finite,csSup_Icc hr.1.le]
    by_cases h : t ∈ K
    · have hbI (H : ℝ → ℝ) (hm : Measurable H) (hbound : ∀ x,|H x|≤1) : IntervalIntegrable H volume t u := by
        have : IsFiniteMeasure (volume.restrict (uIoc t u)) := isFiniteMeasure_restrict.mpr (by rw [uIoc_of_le ht.2]; exact measure_Ioc_lt_top.ne)
        apply intervalIntegrable_iff.mpr
        apply (integrable_const (μ:=volume.restrict (uIoc t u)) (1:ℝ)).mono' hm.aestronglyMeasurable
        exact ae_of_all _ hbound
      have hm : rent t ≤ sellerRent (Icc l u) Q t := by
        dsimp only [rent]; rw [hR,hR]
        apply intervalIntegral.integral_mono_on ht.2 (hbI Z hZ hZ') (hbI Q hQ hQ')
        intro x hx
        by_cases hxK : x ∈ K <;> simp [Z,hxK,(hb x).1]
      have henv := bm38_seller_IC_envelope hr.1 (q:=Q) (U:=fun c => -(c*Q c)-P c) (K:=(1:ℝ≥0))
        (fun c _ => hQ' c) (fun x _ r _ => by linarith [hic x r]) ht
      have hrle : rent t ≤ -(t*Q t)-P t := by linarith [hir u]
      simp [Z,h,g]
      nlinarith [mul_le_mul_of_nonneg_left hrle ha]
    · have hzero : rent t = 0 := by
        dsimp only [rent]; rw [hR,intervalIntegral.integral_of_le ht.2]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx
        exact indicator_of_notMem (fun hxK => h (hK.2 x hxK t ht hx.1.le)) _
      simp [Z,h,hzero]
  have hvir := bm35_virtual_law hreg hZ hZ'
  change (∫ t, (1+α)*t*Z t + α*rent t ∂F) = ∫ t,τ t*Z t ∂F at hvir
  rw [integral_neg,hvir,integral_indicator hKm,←bm34_scale hp g] at hmain
  have hgate : (fun x => τ x*Z x) = K.indicator (fun x => τ x*Q x) := by
    funext x; by_cases hx : x ∈ K <;> simp [Z,hx]
  rw [hgate,integral_indicator hKm,←bm34_scale hp,←mul_neg] at hmain
  exact le_of_mul_le_mul_left hmain (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_reg_row {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f)
    {K : Set ℝ} (hK : IsCap (Icc l u) K) (hp : 0<F K) (τ z : ℝ → ℝ) (hi : Integrable τ F)
    (hτ : MonotoneOn τ (Ico l u)) (hzm : Measurable z) (hz : ∀ c,z c ∈ Icc 0 1) :
    let C := ProbabilityTheory.cond F K
    let m := (F K).toReal * ∫ c,z c ∂C
    m ∈ Icc 0 (F K).toReal ∧ sellerCost F τ m ≤ (F K).toReal * ∫ c,τ c*z c ∂C := by
  classical
  have : IsProbabilityMeasure F := hr.2.2.1
  let C := ProbabilityTheory.cond F K
  have : IsProbabilityMeasure C := cond_isProbabilityMeasure hp.ne'
  let m := (F K).toReal * ∫ c,z c ∂C
  have hzi : Integrable z C := by
    apply (integrable_const (1:ℝ)).mono' hzm.aestronglyMeasurable
    exact ae_of_all _ fun t => (abs_of_nonneg (hz t).1).trans_le (hz t).2
  have hhi : (∫ c,z c ∂C) ≤ 1 := by
    calc ∫ c,z c ∂C ≤ ∫ _,(1:ℝ) ∂C := integral_mono hzi (integrable_const _) (fun x => (hz x).2)
         _ = _ := by simp
  have hab : m ∈ Icc 0 (F K).toReal :=
    ⟨mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun c => (hz c).1)),
     mul_le_of_le_one_right ENNReal.toReal_nonneg hhi⟩
  have hKm := bm34_cap_meas hK
  let Z := K.indicator z
  have hZ (c) : Z c ∈ Icc 0 1 := by by_cases h : c ∈ K <;> simp [Z,h,hz c]
  have hm : ∫ c,Z c ∂F = m := (integral_indicator hKm).trans (bm34_scale hp z).symm
  have HH := bm33_reg_min hr hi hτ (show m ∈ Icc 0 1 from ⟨hab.1,hab.2.trans measureReal_le_one⟩)
       Z (hzm.indicator hKm) hZ hm
  refine ⟨hab,HH.trans_eq ?_⟩
  rw [bm34_scale hp]
  have he : (fun x => τ x*Z x) = K.indicator (fun x => τ x*z x) := by funext x; by_cases h : x ∈ K <;> simp [Z,h]
  rw [he,integral_indicator hKm]

end BilatMatch
end

section
open MeasureTheory Set ProbabilityTheory
namespace BilatMatch

theorem bm34_A_reg {α : ℝ} (ha : 0 ≤ α) {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f)
    (hreg : IsAlphaWeaklyRegular α F (Icc l u) (intervalAlphaCost α F l f))
    (hτ : MonotoneOn (intervalAlphaCost α F l f) (Ico l u)) {K : Set ℝ} (hK : IsCap (Icc l u) K) (hp : 0<F K)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ i,0 < w i) (hw1 : ∑ i,w i=1)
    (A : Mechanism (bilateral (finiteLaw v w) (cond F K))) (had : A.Admissible)
    (hic : A.IsBICOn (wholeLine Unit Unit)) (hir : A.IsIIROn (wholeLine Unit Unit)) :
    ∃ m ∈ massPolytope n (F K).toReal,
      (F K).toReal * (A.GFT + α*A.Rev) ≤ ∑ i,w i*massLagrangian α v (sellerCost F (intervalAlphaCost α F l f)) m i := by
  classical
  have : IsProbabilityMeasure F := hr.2.2.1
  let V := finiteLaw v w
  let C := cond F K
  let J := bilateral V C
  have hV : IsFiniteSupport V := (bm38_weights v w hw hw1).1
  have : IsProbabilityMeasure V := hV.1
  have : IsProbabilityMeasure C := cond_isProbabilityMeasure hp.ne'
  have hJ : J.IsValid := bm34_valid V C
  let q := (F K).toReal
  let τ := intervalAlphaCost α F l f
  let XB := A.interimXB ()
  let XS := A.interimXS ()
  let PB := A.interimPayB ()
  let PS := A.interimPayS ()
  let Q := bm34_Q A
  let m (i : Fin n) := q*XB (v i)
  obtain ⟨hbm,hsm,hQ,hB,hS⟩ := bm34_rows (V:=V) (C:=C) A
  have hiτ : Integrable τ F := bm33_reg_tau hr α
  have hiτC : Integrable τ C := bm34_int_cond hp hiτ
  have hRC (i : Fin n) : m i ∈ Icc 0 q ∧ sellerCost F τ (m i) ≤ q*(∫ c,τ c*Q (v i) c ∂C) := by
    simpa only [m,XB,hB] using bm34_reg_row hr hK hp τ (Q (v i)) hiτ hτ (hbm _) (hQ _)
  have hmon := bm_ic_monoB A (wholeLine Unit Unit) hic ()
  refine ⟨m,⟨fun i => (hRC i).1, fun i j hij => mul_le_mul_of_nonneg_left (hmon trivial trivial (hv.monotone hij)) ENNReal.toReal_nonneg⟩,?_⟩
  have hac := bm38_lag_account hJ A had α (fun _ => bm33_finite_integrable hV _) (fun _ => bm34_int_cond hp (bm34_id_reg hr))
  change A.GFT + α*A.Rev = (∑ _ : Unit, ∫ t,t*XB t+α*PB t ∂V) + ∑ _ : Unit, ∫ t,-(t*XS t)+α*PS t ∂C at hac
  simp only [Fintype.sum_unique] at hac
  have hbuyer (i : Fin n) := bm34_buyer_env v hv ha XB PB (fun a b => hic.1 () a trivial b trivial)
    (fun a => hir.1 () a trivial) i
  have hXB (c) : XS c ∈ Icc 0 1 := by
    dsimp only [XS]; rw [hS]
    refine ⟨integral_nonneg (fun v => (hQ v c).1),?_⟩
    calc (∫ v,bm34_Q A v c ∂V) ≤ ∫ _,(1:ℝ) ∂V := integral_mono (bm33_finite_integrable hV _) (integrable_const _) (fun v => (hQ v c).2)
         _ = _ := by simp
  have hSeller := bm34_gate_reg hr ha hreg hK hp XS PS (bm38_interimS_meas A hJ ()) hXB
    ((bm38_int_pay hJ A had).2 ()) (fun a b => hic.2 () a trivial b trivial) (fun a => hir.2 () a trivial)
  have hSI : (∫ c,τ c*XS c ∂C) = ∑ i,w i*∫ c,τ c*Q (v i) c ∂C := by
    have H (c) : τ c*XS c = ∑ i, w i*(τ c*Q (v i) c) := by
      dsimp only [XS]
      rw [hS,bm34_weights v w hw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [Q]; ring
    simp_rw [H]
    rw [integral_finsetSum _ (fun i _ => (bm33_M_integrable hiτC (hbm (v i)) (hQ (v i))).const_mul (w i))]
    simp only [integral_const_mul]
    rfl
  change (∫ t,-(t*XS t)+α*PS t ∂C) ≤ -(∫ c,τ c*XS c ∂C) at hSeller
  rw [hSI] at hSeller
  rw [hac,bm34_weights v w hw]
  have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hSeller
    (∑ i,w i*(v i * XB (v i)+α*PB (v i)))) (show 0 ≤ q from ENNReal.toReal_nonneg)
  apply hstep.trans
  rw [mul_add,mul_neg,Finset.mul_sum,Finset.mul_sum,← sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hB' := mul_le_mul_of_nonneg_left (hbuyer i) (show 0≤q from ENNReal.toReal_nonneg)
  have hT := sub_le_sub hB' (hRC i).2
  have hweight := mul_le_mul_of_nonneg_left hT (hw i).le
  convert hweight using 1
  · ring
  · have hs : (∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*m t) =
        q * ∑ t ∈ Finset.univ.filter (· < i),(nextVal v t-v t)*XB (v t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [m]; ring
    rw [massLagrangian,hs]
    dsimp only [m]
    ring
end BilatMatch
end

section
open Set MeasureTheory ProbabilityTheory
namespace BilatMatch
private theorem bm34_compact_reg {n : ℕ} (q : ℝ) : IsCompact (massPolytope n q) := by
  have he : massPolytope n q = Set.Icc (0 : Fin n → ℝ) (fun _ => q) ∩ {m | Monotone m} := by
    ext m
    change ((∀i, 0 ≤ m i ∧ m i ≤ q) ∧ _) ↔ ((_ ∧ _) ∧ _)
    exact ⟨fun ⟨h,hm⟩ => ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,hm⟩,
      fun ⟨⟨hl,hu⟩,hm⟩ => ⟨fun i => ⟨hl i,hu i⟩,hm⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right isClosed_monotone

theorem bm34_upper_reg (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) {l u : ℝ} {f : ℝ → ℝ} (hr : IsRegularIntervalLaw F l u f)
    (hds : DS=Icc l u) (htau : τα=intervalAlphaCost α F l f) (κ : Set ℝ) (hκ : IsCap DS κ) (hpos : 0 < F κ)
    {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (w : Fin n → ℝ) (hw : ∀ ℓ, 0 < w ℓ)
    (hw1 : ∑ ℓ,w ℓ=1) :
    ∃ m ∈ massPolytope n (F κ).toReal,
      (∀ m' ∈ massPolytope n (F κ).toReal, ∑ i,w i*massLagrangian α v (sellerCost F τα) m' i ≤
        ∑ i,w i*massLagrangian α v (sellerCost F τα) m i) ∧
      ((F κ).toReal : EReal) * Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ)) α ≤
        ((∑ i,w i*massLagrangian α v (sellerCost F τα) m i : ℝ) : EReal) := by
  classical
  subst DS τα
  have : IsProbabilityMeasure F := hr.2.2.1
  let τ := intervalAlphaCost α F l f
  let q := (F κ).toReal
  have hq : 0 < q := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have ht : MonotoneOn τ (Ico l u) := by
    have hall (x : ℝ) (hx : x ∈ Ico l u) : 0 < F (Ici x) := lt_of_lt_of_le
      (bm33_interval_mass_pos hr hx.1 hx.2 (le_rfl : u ≤ u)) (measure_mono (fun _ hy => hy.1.le))
    exact fun x hx y hy h => hF.2 ⟨⟨hx.1,hx.2.le⟩,hall x hx⟩ ⟨⟨hy.1,hy.2.le⟩,hall y hy⟩ h
  let L := fun m : Fin n → ℝ => ∑ i,w i*massLagrangian α v (sellerCost F τ) m i
  have hC := bm33_reg_continuous hr (bm33_reg_tau hr α)
  have hL : Continuous L := by
    dsimp only [L,massLagrangian]
    fun_prop
  have hn : (massPolytope n q).Nonempty := ⟨fun _ => 0,⟨fun _ => ⟨le_rfl,hq.le⟩,monotone_const⟩⟩
  obtain ⟨m,hm,hmax⟩ := (bm34_compact_reg q).exists_isMaxOn hn hL.continuousOn
  refine ⟨m,hm,fun _ h => hmax h,?_⟩
  have hb : Valpha (bilateral (finiteLaw v w) (cond F κ)) α ≤ ((L m/q:ℝ):EReal) := by
    apply iSup₂_le
    rintro A ⟨had,hic,hir⟩
    apply EReal.coe_le_coe_iff.mpr
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    obtain ⟨z,hz,h⟩ := bm34_A_reg hα hr hF ht hκ hpos v hv w hw hw1 A had hic hir
    exact h.trans (hmax hz)
  have hh := mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr hq.le)
  rw [←EReal.coe_mul] at hh
  have he : q*(L m/q) = L m := by field_simp
  rwa [he] at hh
end BilatMatch
end

section
open MeasureTheory BilatMatch Set

theorem proven (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (F : Measure ℝ) (DS : Set ℝ)
    (τα : ℝ → ℝ) (hF : IsAlphaWeaklyRegular α F DS τα) {n : ℕ} (v : Fin n → ℝ)
    (hv : StrictMono v)
    (hbil : ∀ w : Fin n → ℝ, (∀ ℓ, 0 < w ℓ) → ∑ ℓ, w ℓ = 1 → ∀ κ : Set ℝ, IsCap DS κ →
      0 < F κ →
      ((β * (FB (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ))).toReal : ℝ) : EReal) ≤
        Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F κ)) α) :
    ∃ z : Set ℝ → ℝ → ℝ → ℝ, IsCapCompatible (Set.range v) DS z ∧
      ∀ κ : Set ℝ, IsCap DS κ → ∀ ℓ : Fin n,
        β * ∫ c in κ, max (v ℓ - c) 0 ∂F ≤ typewise α (Set.range v) DS F (z κ) (v ℓ) := by
  classical
  have : IsProbabilityMeasure F := by
    rcases hF.1 with ⟨hf,_,_⟩ | ⟨_,_,_,hf,_,_⟩
    · exact hf.1
    · exact hf.2.2.1
  let Cap := {κ : Set ℝ // IsCap DS κ}
  let q (c : Cap) := (F c.val).toReal
  let b (c : Cap) (i : Fin n) := β * ∫ x in c.val, max (v i - x) 0 ∂F
  have hq (c : Cap) : q c ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have hN : IsNaturalDomain F DS := by
    rcases hF.1 with ⟨hf,h,_⟩ | ⟨l,u,f,hf,h,_⟩
    · exact Or.inl ⟨hf,h⟩
    · exact Or.inr ⟨l,u,f,hf,h⟩
  obtain ⟨K,hK⟩ := bm38_bounded (bm38_natural_aux hN)
  have hInt (i : Fin n) : Integrable (fun x => max (v i-x) 0) F := by
    apply (integrable_const (|v i|+|K|)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hK] with x hx
    change |max (v i-x) 0| ≤ |v i|+|K|
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith [(show -K ≤ x from hx.1),le_abs_self K,le_abs_self (v i)]
    · positivity
  have hb : Monotone b := by
    intro c d hcd i
    apply mul_le_mul_of_nonneg_left _ hβ
    exact setIntegral_mono_set (hInt i).integrableOn (ae_of_all _ fun _ => le_max_right _ _) (Filter.Eventually.of_forall hcd)
  obtain ⟨_,_,hcont,hconv,_⟩ := bm33_direct α hα F DS τα hF
  have hw (c : Cap) (w : Fin n → ℝ) (hwp : ∀ i, 0 < w i) (hw1 : ∑ i,w i=1) :
      ∃ m ∈ massPolytope n (q c), ∑ i,w i*b c i ≤ ∑ i,w i*massLagrangian α v (sellerCost F τα) m i := by
    by_cases hp : 0 < F c.val
    · have HU : ∃ m ∈ massPolytope n (F c.val).toReal,
          (((F c.val).toReal:ℝ):EReal) * Valpha (bilateral (finiteLaw v w) (ProbabilityTheory.cond F c.val)) α ≤
            ((∑ i, w i*massLagrangian α v (sellerCost F τα) m i : ℝ):EReal) := by
        rcases hF.1 with ⟨hf,_,_⟩ | ⟨l,u,f,hr,hds,htau⟩
        · obtain ⟨m,hm,_,h⟩ := bm34_upper_finite α hα F DS τα hF hf c.val c.property hp v hv w hwp hw1
          exact ⟨m,hm,h⟩
        · obtain ⟨m,hm,_,h⟩ := bm34_upper_reg α hα F DS τα hF hr hds htau c.val c.property hp v hv w hwp hw1
          exact ⟨m,hm,h⟩
      obtain ⟨m,hmp,heq⟩ := HU
      refine ⟨m,hmp,?_⟩
      have hG := bm35_fb_cond hF v w hwp hw1 c.val hp
      have hB := hbil w hwp hw1 c.val c.property hp
      have hmul := mul_le_mul_of_nonneg_left hB
        (show (0 : EReal) ≤ ((F c.val).toReal : EReal) from EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
      have hfinal := hmul.trans heq
      rw [←EReal.coe_mul,EReal.coe_le_coe_iff] at hfinal
      calc
        ∑ i,w i*b c i = β * ∑ i,w i * ∫ x in c.val,max (v i-x) 0 ∂F := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by dsimp [b]; ring
        _ = _ := by rw [←hG]; ring
        _ ≤ _ := hfinal
    · have hzero : F c.val = 0 := le_antisymm (le_of_not_gt hp) (bot_le)
      have hc0 (x : ℝ) : cutoffAlloc F 0 x = 0 := by
        unfold cutoffAlloc
        split_ifs with h h'
        · have hn : (0-(F (Iio x)).toReal)/(F {x}).toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg
             (by simp) ENNReal.toReal_nonneg
          rw [max_eq_left hn]; norm_num
        · exact False.elim (not_lt_of_ge ENNReal.toReal_nonneg h')
        · rfl
      refine ⟨fun _ => 0,⟨fun _ => ⟨le_rfl,(hq c).1⟩,monotone_const⟩,?_⟩
      simp [b, Measure.restrict_eq_zero.mpr hzero, massLagrangian,sellerCost,hc0]
  obtain ⟨m,hm,hall⟩ := bm35_coordinated α hα v hv.monotone _ hcont hconv q hq b hb hw
  exact bm35_direct_realize α hα v hv F DS τα hF b m hm hall
end
end Proof35

namespace Proof37
open _root_.BilatMatch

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

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_sorted {F : Measure ℝ} (hF : IsFiniteSupport F) :
    StrictMono (fun k : Fin (nAtoms F) => sortedAtom F k) ∧
    range (fun k : Fin (nAtoms F) => sortedAtom F k) = atoms F := by
  classical
  let h := (bm_finite_atoms hF).1
  let T := h.toFinset
  have he : T.card = nAtoms F := by simp [nAtoms,sortedAtoms,h,T]
  have hv : (fun k : Fin (nAtoms F) => sortedAtom F k) = T.orderEmbOfFin he := by
    funext k
    rw [Finset.orderEmbOfFin_apply]
    have ht : (T.sort (· ≤ ·)).length = nAtoms F := (T.length_sort (· ≤ ·)).trans he
    have hk : k.val < (T.sort (· ≤ ·)).length := ht.symm ▸ k.2
    simp only [sortedAtom,sortedAtoms,dif_pos h,List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hk]
    rfl
  rw [hv]
  exact ⟨(T.orderEmbOfFin he).strictMono,(T.range_orderEmbOfFin he).trans h.coe_toFinset⟩

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_enum_sum {F : Measure ℝ} (hF : IsFiniteSupport F) :
    F = ∑ i : Fin (nAtoms F), F {sortedAtom F i} • Measure.dirac (sortedAtom F i) := by
  classical
  let M := (bm_finite_atoms hF).1.toFinset
  have h := bm37_sorted hF
  have hs : F = ∑ x ∈ M, F {x} • Measure.dirac x := Measure.ae_mem_finset_iff.mp
    (by simpa [M] using (bm_finite_atoms hF).2)
  apply hs.trans
  symm
  apply Finset.sum_bij (fun (i : Fin (nAtoms F)) _ => sortedAtom F i)
  · intro i _
    exact (bm_finite_atoms hF).1.mem_toFinset.mpr (h.2 ▸ mem_range_self i)
  · exact fun _ _ _ _ he => h.1.injective he
  · intro x hx
    have : x ∈ range (fun i : Fin (nAtoms F) => sortedAtom F i) := h.2 ▸ (bm_finite_atoms hF).1.mem_toFinset.mp hx
    obtain ⟨i,rfl⟩ := this
    exact ⟨i,Finset.mem_univ _,rfl⟩
  · intros; rfl

end BilatMatch
end

section
open Set
open scoped BigOperators RealInnerProductSpace

namespace BilatMatch
/-- A weighted projection onto the cone of nondecreasing score vectors on a finite report domain. -/
theorem bm38_isotonic_projection {ι : Type*} [Fintype ι] [Preorder ι]
    (p s : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ z : ι → ℝ, Monotone z ∧
      ∀ w : ι → ℝ, Monotone w → ∑ i, p i*(s i-z i)*(w i-z i) ≤ 0 := by
  classical
  let d (i : ι) := Real.sqrt (p i)
  have hd (i) : 0 < d i := Real.sqrt_pos.mpr (hp i)
  let cone : Set (EuclideanSpace ℝ ι) := {v | Monotone fun i => v i / d i}
  have hclosed : IsClosed cone := by
    have he : cone = ⋂ i : ι, ⋂ j : ι, ⋂ _ : i ≤ j, {v : EuclideanSpace ℝ ι | v i / d i ≤ v j / d j} := by
      ext v
      simp only [cone,mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij => h hij,fun h _ _ hij => h _ _ hij⟩
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((PiLp.continuous_apply _ _ i).div_const _) ((PiLp.continuous_apply _ _ j).div_const _)
  have hconvex : Convex ℝ cone := by
    intro a ha b hb x y hx hy hsum i j hij
    have he (k) : (x • a + y • b) k / d k = x*(a k/d k) + y*(b k/d k) := by
      change (x*a k + y*b k)/d k = _
      ring
    change (x • a + y • b) i / d i ≤ (x • a + y • b) j / d j
    rw [he,he]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha hij) hx) (mul_le_mul_of_nonneg_left (hb hij) hy)
  have hne : cone.Nonempty := ⟨0,fun i j hij => by simp⟩
  let vec (f : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => d i * f i)
  obtain ⟨v,hv,hn⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconvex (vec s)
  let z (i : ι) := v i / d i
  have hvz (i) : v i = d i * z i := by
    dsimp [z]
    field_simp [(hd i).ne']
  refine ⟨z,hv,fun w hw => ?_⟩
  have hw' : vec w ∈ cone := by
    intro i j hij
    change d i * w i / d i ≤ d j * w j / d j
    simpa [mul_div_cancel_left₀ _ (hd _).ne'] using hw hij
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconvex hv).mp hn (vec w) hw'
  rw [PiLp.inner_apply] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  change p i*(s i-z i)*(w i-z i) = (d i*w i-v i)*(d i*s i-v i)
  rw [hvz i]
  have hd2 : (d i)^2 = p i := Real.sq_sqrt (hp i).le
  rw [← hd2]
  ring
end BilatMatch
end

section
open Set Filter
open scoped Topology

namespace BilatMatch
variable {ι : Type*} [Fintype ι] [Preorder ι] {p s z : ι → ℝ}
def BM38Projection (p s z : ι → ℝ) : Prop :=
  Monotone z ∧ ∀ w : ι → ℝ, Monotone w → ∑ i, p i*(s i-z i)*(w i-z i) ≤ 0

theorem bm38_ironing_le (hp : BM38Projection p s z) {q : ι → ℝ} (hq : Monotone q) :
    ∑ i, (p i*s i)*q i ≤ ∑ i, (p i*z i)*q i := by
  have h := hp.2 (fun i => z i+q i) (hp.1.add hq)
  rw [← sub_nonpos,← Finset.sum_sub_distrib]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bm38_ironing_eq (hp : BM38Projection p s z) {q : ι → ℝ}
    (hflat : ∀ i j, z i = z j → q i = q j) :
    ∑ i, (p i*s i)*q i = ∑ i, (p i*z i)*q i := by
  let P := ∑ i, p i*(s i-z i)*q i
  have hgood (i j : ι) : ∀ᶠ t : ℝ in 𝓝 0, i ≤ j → z i+t*q i ≤ z j+t*q j := by
    by_cases hij : i ≤ j
    · rcases (hp.1 hij).lt_or_eq with hlt|heq
      · have hi : ContinuousAt (fun t : ℝ => z i+t*q i) 0 := by fun_prop
        have hj : ContinuousAt (fun t : ℝ => z j+t*q j) 0 := by fun_prop
        exact (hi.eventually_lt hj (by simpa using hlt)).mono (fun _ h _ => h.le)
      · exact Eventually.of_forall (fun _ _ => by rw [heq,hflat i j heq])
    · exact Eventually.of_forall (fun _ h => (hij h).elim)
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≤ j → z i+t*q i ≤ z j+t*q j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hgood i j
  have hmax : IsLocalMax (fun t : ℝ => t*P) 0 := by
    filter_upwards [hall] with t ht
    have hh := hp.2 (fun i => z i+t*q i) (fun _ _ hij => ht _ _ hij)
    change t*P ≤ 0*P
    rw [zero_mul]
    convert hh using 1
    dsimp [P]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd : deriv (fun t : ℝ => t*P) 0 = 1 * P := ((hasDerivAt_id (0 : ℝ)).mul_const P).deriv
  have h0 : P = 0 := by linarith [hmax.deriv_eq_zero]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert h0 using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bm38_ironing_upper (h : BM38Projection p s z) (hp : ∀ i, 0 < p i) {b : ι → ℝ} (hb : Monotone b)
    (hraw : ∀ i, s i ≤ b i) : ∀ i, z i ≤ b i := by
  classical
  have hk := h.2 (fun i => min (z i) (b i)) (h.1.min hb)
  let T := fun i => p i*(s i-z i)*(min (z i) (b i)-z i)
  have hn (i : ι) : 0 ≤ T i := by
    dsimp [T]
    by_cases hi : z i ≤ b i
    · simp [min_eq_left hi]
    · rw [min_eq_right (le_of_not_ge hi)]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (hp i).le (sub_nonpos.mpr ((hraw i).trans (le_of_not_ge hi))))
        (sub_nonpos.mpr (le_of_not_ge hi))
  intro i
  by_contra! hi
  have ht : 0 < T i := by
    dsimp [T]
    rw [min_eq_right hi.le]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hp i) (sub_neg.mpr ((hraw i).trans_lt hi))) (sub_neg.mpr hi)
  have hsum : T i ≤ ∑ i, T i := Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  exact (not_lt_of_ge hk) (ht.trans_le hsum)

theorem bm38_ironing_lower (h : BM38Projection p s z) (hp : ∀ i, 0 < p i) {b : ι → ℝ} (hb : Monotone b)
    (hraw : ∀ i, b i ≤ s i) : ∀ i, b i ≤ z i := by
  classical
  have hk := h.2 (fun i => max (z i) (b i)) (h.1.max hb)
  let T := fun i => p i*(s i-z i)*(max (z i) (b i)-z i)
  have hn (i : ι) : 0 ≤ T i := by
    dsimp [T]
    by_cases hi : b i ≤ z i
    · simp [max_eq_left hi]
    · rw [max_eq_right (le_of_not_ge hi)]
      exact mul_nonneg (mul_nonneg (hp i).le (sub_nonneg.mpr ((le_of_not_ge hi).trans (hraw i))))
        (sub_nonneg.mpr (le_of_not_ge hi))
  intro i
  by_contra! hi
  have ht : 0 < T i := by
    dsimp [T]
    rw [max_eq_right hi.le]
    exact mul_pos (mul_pos (hp i) (sub_pos.mpr (hi.trans_le (hraw i)))) (sub_pos.mpr hi)
  have hsum : T i ≤ ∑ i, T i := Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  exact (not_lt_of_ge hk) (ht.trans_le hsum)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm38_int_atoms {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ = ∑ t ∈ D, μ.real {t} * f t := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hfull, smul_eq_mul] using
    (setIntegral_finset (μ := μ) D (IntegrableOn.finset (f := f)))

theorem bm38_virtual_cost_bound {μ : Measure ℝ}
    {α : ℝ} (hα : 0 ≤ α) (c : ℝ) : (1+α)*c ≤ alphaVirtualCost α μ c := by
  have h : c ≤ virtualCost μ c := by
    unfold virtualCost
    split
    · rename_i hn
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg
        (sub_nonneg.mpr (csSup_le hn (fun _ ht => ht.2.le))) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    · exact le_rfl
  unfold alphaVirtualCost
  linarith [mul_le_mul_of_nonneg_left h hα]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

structure BM38Iron (F : Measure ℝ) (s z : ℝ → ℝ) : Prop where
  measurable : Measurable z
  monotone : MonotoneOn z (atoms F)
  ironing : ∀ q : ℝ → ℝ, MonotoneOn q (atoms F) →
    (∫ c, s c * q c ∂F) ≤ ∫ c, z c * q c ∂F
  exactAt : ∀ q : ℝ → ℝ, (∀ i ∈ atoms F, ∀ j ∈ atoms F, z i = z j → q i = q j) →
    (∫ c, s c * q c ∂F) = ∫ c, z c * q c ∂F
  upper : ∀ b : ℝ → ℝ, MonotoneOn b (atoms F) → (∀ t ∈ atoms F, s t ≤ b t) → ∀ t ∈ atoms F, z t ≤ b t
  lower : ∀ b : ℝ → ℝ, MonotoneOn b (atoms F) → (∀ t ∈ atoms F, b t ≤ s t) → ∀ t ∈ atoms F, b t ≤ z t

theorem bm38_finite_iron {F : Measure ℝ} (hf : IsFiniteSupport F) (s : ℝ → ℝ) :
    ∃ z : ℝ → ℝ, BM38Iron F s z := by
  classical
  let : IsProbabilityMeasure F := hf.1
  obtain ⟨hf',ha⟩ := bm_finite_atoms hf
  let D := hf'.toFinset
  have hmem (t : ℝ) : t ∈ D ↔ t ∈ atoms F := hf'.mem_toFinset
  have hfull : ∀ᵐ t ∂F, t ∈ D := ha.mono (fun t h => (hmem t).mpr h)
  let p (i : D) := F.real {(i : ℝ)}
  have hp (i : D) : 0 < p i := ENNReal.toReal_pos ((hmem i).mp i.prop).ne' (measure_ne_top _ _)
  obtain ⟨v,hv⟩ := bm38_isotonic_projection p (fun i : D => s i) hp
  change BM38Projection p (fun i : D => s i) v at hv
  let z (t : ℝ) := if h : t ∈ D then v ⟨t,h⟩ else 0
  have hz (i : D) : z i = v i := dif_pos i.prop
  have hsum (g q : ℝ → ℝ) :
      (∫ t, g t*q t ∂F) = ∑ i : D, (p i*g i)*q i := by
    rw [bm38_int_atoms hfull,← Finset.sum_attach,Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro i _
    change F.real {i.val} * (g i * q i) = (F.real {i.val} * g i) * q i
    ring
  refine ⟨z,?_,?_,?_,?_,?_,?_⟩
  · apply measurable_of_measurable_on_compl_finite _ D.finite_toSet
    have he : ((D : Set ℝ)ᶜ).domRestrict z = fun _ => 0 := by
      funext x
      exact dif_neg x.prop
    rw [he]
    exact measurable_const
  · intro i hi j hj hij
    let a : D := ⟨i,(hmem i).mpr hi⟩
    let b : D := ⟨j,(hmem j).mpr hj⟩
    change z a ≤ z b
    rw [hz,hz]
    exact hv.1 (show a ≤ b from hij)
  · intro q hq
    rw [hsum,hsum]
    simp_rw [hz]
    exact bm38_ironing_le hv (fun (i j : D) hij => hq ((hmem i).mp i.prop) ((hmem j).mp j.prop) hij)
  · intro q hq
    rw [hsum,hsum]
    simp_rw [hz]
    exact bm38_ironing_eq hv (fun i j h => hq i ((hmem i).mp i.prop) j ((hmem j).mp j.prop) ((hz i).trans (h.trans (hz j).symm)))
  · intro b hm hb t ht
    let i : D := ⟨t,(hmem _).mpr ht⟩
    change z i ≤ b i
    rw [hz]
    exact bm38_ironing_upper hv hp (fun (i j : D) hij => hm ((hmem i).mp i.prop) ((hmem j).mp j.prop) hij)
      (fun i => hb i ((hmem i).mp i.prop)) i
  · intro b hm hb t ht
    let i : D := ⟨t,(hmem _).mpr ht⟩
    change b i ≤ z i
    rw [hz]
    exact bm38_ironing_lower hv hp (fun (i j : D) hij => hm ((hmem i).mp i.prop) ((hmem j).mp j.prop) hij)
      (fun i => hb i ((hmem i).mp i.prop)) i
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_fill_cover {F : Measure ℝ} (hf : IsFiniteSupport F) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ atoms F, F.real (Iio x) ≤ q ∧ q ≤ F.real (Iic x) := by
  classical
  let : IsProbabilityMeasure F := hf.1
  let D := (bm_finite_atoms hf).1.toFinset
  have hd : ∀ᵐ x ∂F, x ∈ D := by simpa [D] using (bm_finite_atoms hf).2
  have hn : D.Nonempty := hd.exists
  let U := D.filter (fun x => q ≤ F.real (Iic x))
  have hu : U.Nonempty := by
    let m := D.max' hn
    have hmass : F (Iic m) = 1 := (prob_compl_eq_zero_iff measurableSet_Iic).mp
      (mem_ae_iff.mp (hd.mono fun x hx => D.le_max' x hx))
    exact ⟨m,Finset.mem_filter.mpr ⟨D.max'_mem hn,by simpa [measureReal_def,hmass] using hq.2⟩⟩
  let x := U.min' hu
  have hx := Finset.mem_filter.mp (U.min'_mem hu)
  refine ⟨x,(bm_finite_atoms hf).1.mem_toFinset.mp hx.1,?_,hx.2⟩
  let L := D.filter (· < x)
  by_cases hl : L.Nonempty
  · let y := L.max' hl
    have hy : y ∈ D ∧ y < x := Finset.mem_filter.mp (L.max'_mem hl)
    have heq : Iio x =ᵐ[F] Iic y := by
      filter_upwards [hd] with t ht
      apply propext
      exact ⟨fun h => L.le_max' _ (Finset.mem_filter.mpr ⟨ht,h⟩),fun h => h.trans_lt hy.2⟩
    rw [measureReal_congr heq]
    by_contra! h
    exact hy.2.not_ge (U.min'_le y (Finset.mem_filter.mpr ⟨hy.1,h.le⟩))
  · have he : ∀ᵐ x' ∂F, x' ∉ Iio x :=
      hd.mono (fun y hy hlt => hl ⟨y,Finset.mem_filter.mpr ⟨hy,hlt⟩⟩)
    have he' : (Iio x)ᶜ ∈ ae F := he
    have hm : F (Iio x) = 0 := by simpa only [compl_compl] using mem_ae_iff.mp he'
    simpa [measureReal_def,hm] using hq.1

private theorem bm37_cdf_width {F : Measure ℝ} [IsFiniteMeasure F] (x : ℝ) :
    F.real {x} = F.real (Iic x) - F.real (Iio x) := by
  simpa [Iic_sdiff_Iio_same] using
    measureReal_sdiff (μ := F) (s₁ := Iic x) (s₂ := Iio x) Iio_subset_Iic_self measurableSet_Iio

def bm37Part (F : Measure ℝ) (q x : ℝ) : ℝ :=
  min (F.real {x}) (max 0 (q - F.real (Iio x)))

theorem bm37_part_below {F : Measure ℝ} [IsFiniteMeasure F] {q x : ℝ} (hq : F.real (Iic x) ≤ q) :
    bm37Part F q x = F.real {x} := by
  unfold bm37Part
  apply min_eq_left
  exact (by linarith [bm37_cdf_width (F:=F) x] : F.real {x} ≤ q - F.real (Iio x)).trans (le_max_right _ _)

theorem bm37_part_above {F : Measure ℝ} [IsFiniteMeasure F] {q x : ℝ} (hq : q ≤ F.real (Iio x)) :
    bm37Part F q x = 0 := by simp [bm37Part,max_eq_left (sub_nonpos.mpr hq),measureReal_nonneg]

theorem bm37_part_mid {F : Measure ℝ} [IsFiniteMeasure F] {q x : ℝ}
    (hL : F.real (Iio x) ≤ q) (hR : q ≤ F.real (Iic x)) :
    bm37Part F q x = q - F.real (Iio x) := by
  unfold bm37Part
  rw [max_eq_right (sub_nonneg.mpr hL), min_eq_right]
  linarith [bm37_cdf_width (F:=F) x]

theorem bm37_curve_knot {F : Measure ℝ} (hf : IsFiniteSupport F) (s : ℝ → ℝ)
    {x q : ℝ} (hx : x ∈ atoms F) (hL : F.real (Iio x) ≤ q) (hR : q ≤ F.real (Iic x)) :
    cumCurve F s q = (∫ t in Iio x, s t ∂F) + s x * (q - F.real (Iio x)) := by
  classical
  let : IsProbabilityMeasure F := hf.1
  let D := (bm_finite_atoms hf).1.toFinset
  have hd : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using (bm_finite_atoms hf).2
  rw [← integral_indicator measurableSet_Iio, bm38_int_atoms hd]
  unfold cumCurve
  rw [finsum_mem_eq_finite_toFinset_sum _ (bm_finite_atoms hf).1]
  change ∑ t ∈ D, s t * bm37Part F q t = _ + _
  have hxD : x ∈ D := (bm_finite_atoms hf).1.mem_toFinset.mpr hx
  rw [← Finset.sum_erase_add D _ hxD,← Finset.sum_erase_add D (fun t => F.real {t} * (Iio x).indicator s t) hxD]
  rw [bm37_part_mid hL hR,indicator_of_notMem (s := Iio x) (not_lt_of_ge (le_refl x)),mul_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hy).1 with h|h
  · rw [bm37_part_below ((measureReal_mono (Iic_subset_Iio.mpr h)).trans hL),indicator_of_mem (s := Iio x) h]
    ring
  · rw [bm37_part_above (hR.trans (measureReal_mono (Iic_subset_Iio.mpr h))),indicator_of_notMem (s := Iio x) h.not_gt]
    simp
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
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

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_integrable {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) : Integrable f F := by
  let : IsProbabilityMeasure F := hf.1
  exact bm6_int_any (bm_finite_atoms hf).1 (bm_finite_atoms hf).2 f

theorem bm37_weights {F : Measure ℝ} (hf : IsFiniteSupport F) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ∃ w : ℝ → ℝ, Antitone w ∧ (∀ t, w t ∈ Icc (0:ℝ) 1) ∧ (∫ t, w t ∂F) = q ∧
      ∀ f : ℝ → ℝ, cumCurve F f q = ∫ t, f t * w t ∂F := by
  classical
  let : IsProbabilityMeasure F := hf.1
  obtain ⟨x,hx,hl,hr⟩ := bm37_fill_cover hf hq
  let m := F.real {x}
  let L := F.real (Iio x)
  let r := (q-L)/m
  have pm : 0 < m := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  have width : m = F.real (Iic x)-L := by
    simpa [m,L,Iic_sdiff_Iio_same] using measureReal_sdiff (μ:=F) (s₁:=Iic x) (s₂:=Iio x) Iio_subset_Iic_self measurableSet_Iio
  have pr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl) pm.le,(div_le_one pm).mpr (by linarith)⟩
  let w (t : ℝ) := if t < x then 1 else if t = x then r else 0
  have hw (t : ℝ) : w t ∈ Icc (0:ℝ) 1 := by
    unfold w; split_ifs <;> first | exact pr | simp
  have he (f : ℝ → ℝ) : (∫ t, f t * w t ∂F) = (∫ t in Iio x, f t ∂F) + f x * (q-L) := by
    have hfun : (fun t => f t*w t) = fun t => (Iio x).indicator f t + ({x} : Set ℝ).indicator (fun t => f t*r) t := by
      funext t
      by_cases h : t < x
      · simp [w,h,h.ne]
      · by_cases h' : t = x <;> simp [w,h,h']
    rw [hfun,integral_add (bm37_integrable hf _) (bm37_integrable hf _),
      integral_indicator measurableSet_Iio,integral_indicator (measurableSet_singleton x)]
    rw [integral_singleton]
    change _ + m * (f x * r) = _
    congr 1
    dsimp [r];field_simp
  refine ⟨w,?_,hw,?_,fun f => (bm37_curve_knot hf f hx hl hr).trans (he f).symm⟩
  · intro a b hab
    by_cases ha : a < x
    · simpa [w,ha] using (hw b).2
    · by_cases hax : a = x
      · subst a; rcases hab.eq_or_lt with rfl|h
        · rfl
        · simpa [w,h.not_gt,h.ne'] using pr.1
      · have hxa : x < a := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm hax)
        have hxb := lt_of_lt_of_le hxa hab
        simp [w,ha,hax,hxb.not_gt,hxb.ne']
  · simpa [L] using he (fun _ => 1)

theorem bm37_curve_cut {F : Measure ℝ} (hf : IsFiniteSupport F) {U : Set ℝ} (hm : MeasurableSet U)
    (hU : ∀ a ∈ atoms F, ∀ b ∈ atoms F, a ≤ b → b ∈ U → a ∈ U) (s : ℝ → ℝ) :
    cumCurve F s (F.real U) = ∫ t in U, s t ∂F := by
  classical
  let : IsProbabilityMeasure F := hf.1
  let D := (bm_finite_atoms hf).1.toFinset
  have hd : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using (bm_finite_atoms hf).2
  rw [← integral_indicator hm,bm38_int_atoms hd,cumCurve,finsum_mem_eq_finite_toFinset_sum _ (bm_finite_atoms hf).1]
  change ∑ t ∈ D, s t * bm37Part F (F.real U) t = _
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := (bm_finite_atoms hf).1.mem_toFinset.mp ht
  by_cases h : t ∈ U
  · have hle : F.real (Iic t) ≤ F.real U :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((bm_finite_atoms hf).2.mono fun a ha hle => hU a ha t ht' hle h))
    rw [bm37_part_below hle,indicator_of_mem h];ring
  · have hle : F.real U ≤ F.real (Iio t) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((bm_finite_atoms hf).2.mono fun a ha hU' => lt_of_not_ge
        (fun hle => h (hU t ht' a ha hle hU'))))
    rw [bm37_part_above hle,indicator_of_notMem h];simp
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm2_int_enum {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) :
    (∫ t, f t ∂F) = ∑ i : Fin (nAtoms F), atomMass F i * f (sortedAtom F i) := by
  classical
  let : IsProbabilityMeasure F := hf.1
  let D := (bm_finite_atoms hf).1.toFinset
  have h := bm37_sorted hf
  rw [bm38_int_atoms (D:=D) (by simpa [D] using (bm_finite_atoms hf).2)]
  symm
  apply Finset.sum_bij (fun (i : Fin (nAtoms F)) _ => sortedAtom F i)
  · intro i _
    exact (bm_finite_atoms hf).1.mem_toFinset.mpr (h.2 ▸ mem_range_self i)
  · exact fun _ _ _ _ he => h.1.injective he
  · intro x hx
    have : x ∈ range (fun i : Fin (nAtoms F) => sortedAtom F i) := h.2 ▸ (bm_finite_atoms hf).1.mem_toFinset.mp hx
    obtain ⟨i,rfl⟩ := this
    exact ⟨i,Finset.mem_univ _,rfl⟩
  · intros; rfl

theorem bm2_prefix {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) {k : ℕ} (hk : k<nAtoms F) :
    (∫ t in Iic (sortedAtom F k), f t ∂F) = ∑ i ∈ Finset.range (k+1), atomMass F i * f (sortedAtom F i) := by
  classical
  rw [← integral_indicator measurableSet_Iic,bm2_int_enum hf]
  let v (i : ℕ) := atomMass F i * f (sortedAtom F i)
  let j : Fin (nAtoms F) := ⟨k,hk⟩
  have hh (i : Fin (nAtoms F)) : sortedAtom F i ≤ sortedAtom F k ↔ i.val < k+1 :=
    ((bm37_sorted hf).1.le_iff_le (a:=i) (b:=j)).trans (show i.val ≤ k ↔ i.val < k+1 by omega)
  change _ = ∑ i ∈ Finset.range (k+1), v i
  calc
    _ = ∑ i : Fin (nAtoms F), (if i.val<k+1 then v i else 0) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i.val<k+1
      · simp [h,v,(hh i).mpr h]
      · simp [h,v,mt (hh i).mp h]
    _ = ∑ i ∈ Finset.range (nAtoms F), (if i<k+1 then v i else 0) := Fin.sum_univ_eq_sum_range (fun i => if i<k+1 then v i else 0) (nAtoms F)
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i; simp; omega

theorem bm2_cum {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k<nAtoms F) :
    atomCum F k = ∑ i ∈ Finset.range (k+1), atomMass F i := by
  let : IsProbabilityMeasure F := hf.1
  simpa [atomCum,measureReal_def] using bm2_prefix hf (fun _ => 1) hk

theorem bm2_mass_pos {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k<nAtoms F) :
    0 < atomMass F k := by
  let : IsProbabilityMeasure F := hf.1
  have h : sortedAtom F k ∈ atoms F := (bm37_sorted hf).2 ▸ mem_range_self (⟨k,hk⟩ : Fin (nAtoms F))
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

theorem bm2_no_lower {F : Measure ℝ} (hf : IsFiniteSupport F) (hn : 0<nAtoms F) :
    ¬∃ y ∈ atoms F, y < sortedAtom F 0 := by
  rintro ⟨y,hy,hh⟩
  obtain ⟨i,rfl⟩ := (bm37_sorted hf).2 ▸ hy
  exact (not_lt_of_ge (show (⟨0,hn⟩ : Fin (nAtoms F)) ≤ i from Nat.zero_le _)) ((bm37_sorted hf).1.lt_iff_lt.mp hh)

theorem bm2_pred {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k+1<nAtoms F) :
    IsGreatest {y | y ∈ atoms F ∧ y < sortedAtom F (k+1)} (sortedAtom F k) ∧
      F.real (Iio (sortedAtom F (k+1))) = atomCum F k := by
  have h := bm37_sorted hf
  let i : Fin (nAtoms F) := ⟨k,by omega⟩
  let j : Fin (nAtoms F) := ⟨k+1,hk⟩
  have hh (l : Fin (nAtoms F)) : (sortedAtom F l < sortedAtom F (k+1)) ↔ sortedAtom F l ≤ sortedAtom F k := by
    exact (h.1.lt_iff_lt (a:=l) (b:=j)).trans ((show l.val < k+1 ↔ l.val ≤ k by omega).trans (h.1.le_iff_le (a:=l) (b:=i)).symm)
  refine ⟨⟨⟨h.2 ▸ mem_range_self i,h.1 (show i<j from Nat.lt_succ_self _)⟩,?_⟩,?_⟩
  · intro y ⟨hy,hlt⟩
    obtain ⟨l,rfl⟩ := h.2 ▸ hy
    exact (hh l).mp hlt
  · apply measureReal_congr
    filter_upwards [(bm_finite_atoms hf).2] with y hy
    obtain ⟨l,rfl⟩ := h.2 ▸ hy
    exact propext (hh l)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
noncomputable def bm37Line (F : Measure ℝ) (z : ℝ → ℝ) (r q : ℝ) :=
  r*q + ∫ t, min (z t - r) 0 ∂F

theorem bm37_line_convex (F : Measure ℝ) (z : ℝ → ℝ) (r : ℝ) :
    ConvexOn ℝ (Icc 0 1) (bm37Line F z r) ∧ ConcaveOn ℝ (Icc 0 1) (bm37Line F z r) := by
  constructor <;> refine ⟨convex_Icc _ _,?_⟩ <;> intro x _ y _ a b _ _ hab <;>
    simp only [bm37Line,smul_eq_mul] <;> nlinarith [congrArg (fun t => t * ∫ v, min (z v - r) 0 ∂F) hab]

theorem bm37_line_minor {F : Measure ℝ} (hf : IsFiniteSupport F) {s z : ℝ → ℝ} (hz : BM38Iron F s z)
    (r : ℝ) {q : ℝ} (hq : q ∈ Icc 0 1) : bm37Line F z r q ≤ cumCurve F s q := by
  obtain ⟨w,hw,h01,hm,hrep⟩ := bm37_weights hf hq
  have h_iron := hz.ironing (fun t => - w t) (fun _ _ _ _ h => neg_le_neg (hw h))
  simp only [mul_neg,integral_neg,neg_le_neg_iff] at h_iron
  have hmin : ∫ t, min (z t-r) 0 ∂F ≤ ∫ t, (z t-r)*w t ∂F := by
    apply integral_mono (bm37_integrable hf _) (bm37_integrable hf _)
    intro t
    by_cases h : 0 ≤ z t-r
    · exact (min_le_right _ _).trans (mul_nonneg h (h01 t).1)
    · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg (neg_nonneg.mpr (not_le.mp h).le) (sub_nonneg.mpr (h01 t).2)])
  simp_rw [sub_mul] at hmin
  rw [integral_sub (bm37_integrable hf _) (bm37_integrable hf _),integral_const_mul,hm] at hmin
  rw [hrep s]
  unfold bm37Line
  linarith

theorem bm37_cut_contact {F : Measure ℝ} (hf : IsFiniteSupport F) {s z : ℝ → ℝ} (hz : BM38Iron F s z)
    (r : ℝ) {D : Set ℝ} (hm : MeasurableSet D)
    (hlo : ∀ t, z t < r → t ∈ D) (hhi : ∀ t ∈ D, z t ≤ r)
    (hflat : ∀ a b, z a = z b → (a ∈ D ↔ b ∈ D)) :
    cumCurve F s (F.real D) = bm37Line F z r (F.real D) := by
  let : IsProbabilityMeasure F := hf.1
  have cut : ∀ a ∈ atoms F, ∀ b ∈ atoms F, a ≤ b → b ∈ D → a ∈ D := by
    intro a ha b hb h hd
    rcases (hz.monotone ha hb h).eq_or_lt with he|hlt
    · exact (hflat a b he).mpr hd
    · exact hlo _ (hlt.trans_le (hhi _ hd))
  rw [bm37_curve_cut hf hm cut]
  let w := D.indicator (fun _ : ℝ => (1 : ℝ))
  have he := hz.exactAt w (fun a _ b _ h => by
    have h' := hflat a b h
    by_cases ha : a ∈ D
    · simp [w,ha,h'.mp ha]
    · simp [w,ha,mt h'.mpr ha])
  have hw (f : ℝ → ℝ) : (fun t => f t*w t) = D.indicator f := by
    funext t; by_cases h : t ∈ D <;> simp [w,h]
  rw [hw,hw,integral_indicator hm,integral_indicator hm] at he
  rw [he]
  have hfun : (fun t => min (z t-r) 0) = D.indicator (fun t => z t-r) := by
    funext t
    by_cases h : t ∈ D
    · simp [h,sub_nonpos.mpr (hhi t h)]
    · simp [h,sub_nonneg.mpr (le_of_not_gt (mt (hlo t) h))]
  unfold bm37Line
  rw [hfun,integral_indicator hm,integral_sub (bm37_integrable hf z).integrableOn (integrable_const _),setIntegral_const]
  simp only [smul_eq_mul];ring
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm2_virtual_zero {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) (hn : 0<nAtoms F) :
    alphaVirtualCost α F (sortedAtom F 0) = (1+α)*sortedAtom F 0 := by
  simp [alphaVirtualCost,virtualCost,bm2_no_lower hf hn];ring

theorem bm2_virtual_step {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k+1<nAtoms F) :
    atomMass F (k+1) * alphaVirtualCost α F (sortedAtom F (k+1)) =
      (1+α)*atomMass F (k+1)*sortedAtom F (k+1) +
      α*atomCum F k*(sortedAtom F (k+1)-sortedAtom F k) := by
  have h := bm2_pred hf hk
  have hne : ∃ y ∈ atoms F, y < sortedAtom F (k+1) := ⟨_, h.1.1⟩
  rw [alphaVirtualCost,virtualCost,if_pos hne,h.1.csSup_eq]
  rw [show (F (Iio (sortedAtom F (k+1)))).toReal = atomCum F k from h.2]
  change atomMass F (k+1) * (_ + α * (_ + _ / atomMass F (k+1))) = _
  field_simp [(bm2_mass_pos hf hk).ne'];ring

theorem bm2_raw_knot {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k<nAtoms F) :
    cumCurve F (alphaVirtualCost α F) (atomCum F k) =
      (∑ i ∈ Finset.range (k+1), atomMass F i * sortedAtom F i) + α * atomCum F k * sortedAtom F k := by
  have he (k) (hk : k<nAtoms F) : cumCurve F (alphaVirtualCost α F) (atomCum F k) =
      ∑ i ∈ Finset.range (k+1), atomMass F i * alphaVirtualCost α F (sortedAtom F i) := by
    rw [← bm2_prefix hf _ hk]
    exact bm37_curve_cut hf measurableSet_Iic (fun _ _ _ _ hl hu => hl.trans hu) _
  rw [he k hk]
  induction k with
  | zero =>
    simp [bm2_virtual_zero hf α hk,bm2_cum hf hk]
    ring
  | succ k ih =>
    have hprev := ih (by omega)
    have heP : atomCum F (k+1) = atomCum F k + atomMass F (k+1) := by
      rw [bm2_cum hf hk,bm2_cum hf (show k<nAtoms F by omega),Finset.sum_range_succ]
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f := fun i => atomMass F i * sortedAtom F i),
      hprev,bm2_virtual_step hf α hk,heP]
    ring

theorem bm2_minorant_le_raw {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k<nAtoms F) :
    minorantAt α F k ≤ (∑ i ∈ Finset.range (k+1), atomMass F i * sortedAtom F i) +
      α * atomCum F k * sortedAtom F k := by
  let : IsProbabilityMeasure F := hf.1
  rw [← bm2_raw_knot hf α hk]
  obtain ⟨z,hz⟩ := bm38_finite_iron hf (alphaVirtualCost α F)
  have hq : atomCum F k ∈ Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa [atomCum] using ENNReal.toReal_mono (b:=1) (by simp) (prob_le_one (μ:=F) (s:=Iic (sortedAtom F k)))⟩
  have hline := bm37_line_convex F z 0
  unfold minorantAt gcm
  apply csSup_le
  · exact ⟨_,_,hline.1,(fun q h => bm37_line_minor hf hz 0 h),rfl⟩
  · exact fun _ ⟨f,_,hf,he⟩ => he ▸ hf _ hq
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_block_line {F : Measure ℝ} (hf : IsFiniteSupport F) {s z : ℝ → ℝ} (hz : BM38Iron F s z)
    (r : ℝ) {q : ℝ} (hq : q ∈ Icc (F.real {t | z t < r}) (F.real {t | z t ≤ r})) :
    gcm (cumCurve F s) q = bm37Line F z r q := by
  let : IsProbabilityMeasure F := hf.1
  let U := {t | z t < r}
  let V := {t | z t ≤ r}
  have hu : MeasurableSet U := measurableSet_lt hz.measurable measurable_const
  have hv : MeasurableSet V := measurableSet_le hz.measurable measurable_const
  have hU := bm37_cut_contact hf hz r hu (fun _ h => h) (fun _ h => h.le)
    (fun _ _ h => by simp [U,h])
  have hV := bm37_cut_contact hf hz r hv (fun _ h => h.le) (fun _ h => h)
    (fun _ _ h => by simp [V,h])
  have dom (E : Set ℝ) : F.real E ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,by simpa [measureReal_def] using (ENNReal.toReal_mono (b:=1) (by simp) (prob_le_one (μ:=F) (s:=E)))⟩
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨(dom U).1.trans hq.1,hq.2.trans (dom V).2⟩
  have hcv := bm37_line_convex F z r
  have ht (q) := bm37_line_minor hf hz r (q:=q)
  let H (t : ℝ) := {y | ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) f ∧ (∀ u ∈ Icc (0:ℝ) 1, f u ≤ cumCurve F s u) ∧ y = f t}
  have hnb : bm37Line F z r q ∈ H q := ⟨_,hcv.1,ht,rfl⟩
  apply le_antisymm
  · apply csSup_le ⟨_,hnb⟩
    rintro _ ⟨f,hf',hm,rfl⟩
    have hc := (hf'.sub hcv.2).convex_le 0
    have h1 : f (F.real U) ≤ bm37Line F z r (F.real U) := (hm _ (dom U)).trans_eq hU
    have h2 : f (F.real V) ≤ bm37Line F z r (F.real V) := (hm _ (dom V)).trans_eq hV
    have h := hc.ordConnected.out ⟨dom U,sub_nonpos.mpr h1⟩ ⟨dom V,sub_nonpos.mpr h2⟩ hq
    exact sub_nonpos.mp h.2
  · exact le_csSup (show BddAbove (H q) from ⟨cumCurve F s q,fun _ ⟨f,_,hm,he⟩ => he ▸ hm q hq'⟩) hnb

theorem bm37_iron_eq {F : Measure ℝ} (hf : IsFiniteSupport F) {s z : ℝ → ℝ} (hz : BM38Iron F s z)
    {x : ℝ} (hx : x ∈ atoms F) : iron F s x = z x := by
  let : IsProbabilityMeasure F := hf.1
  let U := {t : ℝ | z t < z x}
  let V := {t : ℝ | z t ≤ z x}
  have hL : F.real U ≤ F.real (Iio x) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((bm_finite_atoms hf).2.mono fun t ht h =>
      lt_of_not_ge (fun hle => (not_lt_of_ge (hz.monotone hx ht hle)) h)))
  have hR : F.real (Iic x) ≤ F.real V :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((bm_finite_atoms hf).2.mono fun t ht h =>
      hz.monotone ht hx h))
  have hLE : F.real (Iio x) ≤ F.real (Iic x) := measureReal_mono Iio_subset_Iic_self
  have h1 := bm37_block_line hf hz (z x) (q:=F.real (Iio x)) ⟨hL,hLE.trans hR⟩
  have h2 := bm37_block_line hf hz (z x) (q:=F.real (Iic x)) ⟨hL.trans hLE,hR⟩
  change (gcm (cumCurve F s) (F.real (Iic x)) - gcm (cumCurve F s) (F.real (Iio x))) / F.real {x} = z x
  rw [h2,h1]
  have hdiff : F.real (Iic x) - F.real (Iio x) = F.real {x} := by
    simpa [Iic_sdiff_Iio_same] using
      (measureReal_sdiff (μ := F) (s₁ := Iic x) (s₂ := Iio x) Iio_subset_Iic_self measurableSet_Iio).symm
  have hpos : 0 < F.real {x} := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  apply (div_eq_iff hpos.ne').mpr
  unfold bm37Line
  linear_combination z x * hdiff
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm2_gcm_zero {F : Measure ℝ} (hf : IsFiniteSupport F) (s : ℝ → ℝ) :
    gcm (cumCurve F s) 0 = 0 := by
  let : IsProbabilityMeasure F := hf.1
  obtain ⟨z,hz⟩ := bm38_finite_iron hf s
  obtain ⟨r,hr⟩ := ((bm_finite_atoms hf).1.image z).bddBelow
  have he : (∫ t, min (z t-r) 0 ∂F) = 0 := integral_eq_zero_of_ae
    ((bm_finite_atoms hf).2.mono fun t ht => min_eq_right (sub_nonneg.mpr (hr ⟨t,ht,rfl⟩)))
  have hq : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hline := (bm37_line_convex F z r).1
  have hminor := fun q (h : q ∈ Icc (0:ℝ) 1) => bm37_line_minor hf hz r h
  have e0 : cumCurve F s 0 = 0 := by
    unfold cumCurve
    simp [max_eq_left (neg_nonpos.mpr ENNReal.toReal_nonneg)]
  unfold gcm
  have hmem : bm37Line F z r 0 ∈ {y | ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) f ∧
      (∀ u ∈ Icc (0 : ℝ) 1, f u ≤ cumCurve F s u) ∧ y = f 0} := ⟨_,hline,hminor,rfl⟩
  have hu : ∀ y ∈ {y | ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) f ∧
      (∀ u ∈ Icc (0 : ℝ) 1, f u ≤ cumCurve F s u) ∧ y = f 0}, y ≤ 0 :=
    fun _ ⟨f,_,hm,he⟩ => he ▸ (hm 0 hq).trans_eq e0
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hu) (by simpa [bm37Line,he] using le_csSup ⟨0,hu⟩ hmem)

theorem bm2_iron_mass_zero {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) (hn : 0<nAtoms F) :
    atomMass F 0 * ironedCost α F (sortedAtom F 0) = minorantAt α F 0 := by
  let : IsProbabilityMeasure F := hf.1
  have hnull : F (Iio (sortedAtom F 0)) = 0 := by
    have he : (Iio (sortedAtom F 0))ᶜ ∈ ae F :=
      (bm_finite_atoms hf).2.mono fun t ht h => bm2_no_lower hf hn ⟨t,ht,h⟩
    simpa only [compl_compl] using mem_ae_iff.mp he
  unfold ironedCost iron
  rw [hnull,ENNReal.toReal_zero,bm2_gcm_zero hf,sub_zero]
  change atomMass F 0 * (minorantAt α F 0 / atomMass F 0) = _
  field_simp [(bm2_mass_pos hf hn).ne']

theorem bm2_iron_mass_step {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k+1<nAtoms F) :
    atomMass F (k+1) * ironedCost α F (sortedAtom F (k+1)) = minorantAt α F (k+1)-minorantAt α F k := by
  unfold ironedCost iron
  rw [show (F (Iio (sortedAtom F (k+1)))).toReal = atomCum F k from (bm2_pred hf hk).2]
  change atomMass F (k+1) * ((_ - _) / atomMass F (k+1)) = _
  field_simp [(bm2_mass_pos hf hk).ne'];rfl

theorem bm2_coeff_pos {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk : k<nAtoms F) : 0 < atomMass F k + α * atomCum F k :=
    add_pos_of_pos_of_nonneg (bm2_mass_pos hf hk) (mul_nonneg hα ENNReal.toReal_nonneg)

theorem bm2_recon_eq {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk : k<nAtoms F) :
    reconCum α F (k+1) + α * atomCum F k * reconCost α F k = minorantAt α F k := by
  change reconCum α F k + atomMass F k * reconCost α F k + α * atomCum F k * reconCost α F k = _
  have he := div_mul_cancel₀ (minorantAt α F k - reconCum α F k) (bm2_coeff_pos hf hα hk).ne'
  change reconCost α F k * _ = _ at he
  linarith only [show (atomMass F k + α * atomCum F k) * reconCost α F k =
    minorantAt α F k - reconCum α F k by simpa [mul_comm] using he]

theorem bm2_recon_first {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (hα : 0 ≤ α) (hn : 0<nAtoms F) :
    ironedCost α F (sortedAtom F 0) = (1+α)*reconCost α F 0 := by
  have h := bm2_recon_eq hf hα hn
  change 0 + atomMass F 0 * reconCost α F 0 + α * atomCum F 0 * reconCost α F 0 = _ at h
  rw [show atomCum F 0 = atomMass F 0 by simpa using bm2_cum hf hn] at h
  apply (mul_left_cancel₀ (bm2_mass_pos hf hn).ne')
  rw [bm2_iron_mass_zero hf α hn]
  linear_combination -h

theorem bm2_recon_step {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk : k+1<nAtoms F) :
    atomMass F (k+1) * ironedCost α F (sortedAtom F (k+1)) =
    (1+α)*atomMass F (k+1)*reconCost α F (k+1) +
      α*atomCum F k*(reconCost α F (k+1)-reconCost α F k) := by
  have h1 := bm2_recon_eq hf hα (show k<nAtoms F by omega)
  have h2 := bm2_recon_eq hf hα hk
  rw [bm2_iron_mass_step hf α hk,← h1,← h2]
  change reconCum α F (k+1) + atomMass F (k+1) * reconCost α F (k+1) + _ - _ = _
  rw [show atomCum F (k+1) = atomCum F k + atomMass F (k+1) by
    rw [bm2_cum hf hk,bm2_cum hf (show k<nAtoms F by omega),Finset.sum_range_succ]]
  ring
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm2_reconNext {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α) {k : ℕ} (hk : k+1<nAtoms F)
    (hz : (1+α)*reconCost α F k < ironedCost α F (sortedAtom F (k+1))) :
    reconCost α F k < reconCost α F (k+1) := by
  let p := atomMass F (k+1)
  let P := atomCum F k
  let v := reconCost α F k
  let w := reconCost α F (k+1)
  let z := ironedCost α F (sortedAtom F (k+1))
  have hp : 0 < p := bm2_mass_pos hf hk
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hcoef : 0 < (1+α)*p+α*P := by positivity
  have he : p*z=(1+α)*p*w+α*P*(w-v) := bm2_recon_step hf ha hk
  have he' : ((1+α)*p+α*P)*(w-v) = p*(z-(1+α)*v) := by linear_combination -he
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hcoef).mp (he'.symm ▸ mul_pos hp (sub_pos.mpr hz)))

theorem bm2_reconstruct_strict {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α) :
    StrictMono (fun i : Fin (nAtoms F) => reconCost α F i) := by
  classical
  obtain ⟨z,hz⟩ := bm38_finite_iron hf (alphaVirtualCost α F)
  have ho := bm37_sorted hf
  have hsat (k : ℕ) (hk : k<nAtoms F) : sortedAtom F k ∈ atoms F := ho.2 ▸ mem_range_self (⟨k,hk⟩ : Fin (nAtoms F))
  have hid (k : ℕ) (hk : k<nAtoms F) : ironedCost α F (sortedAtom F k) = z (sortedAtom F k) := bm37_iron_eq hf hz (hsat k hk)
  have hmono : MonotoneOn (fun t : ℝ => (1+α)*t) (atoms F) :=
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by linarith)
  have hlo := hz.lower _ hmono (fun t _ => bm38_virtual_cost_bound ha t)
  have first (hn : 0<nAtoms F) : reconCost α F 0 ≤ sortedAtom F 0 := by
    have p := bm2_mass_pos hf hn
    have h := bm2_minorant_le_raw hf α hn
    have h0 := bm2_iron_mass_zero hf α hn
    rw [bm2_recon_first hf ha hn] at h0
    simp [bm2_cum hf hn] at h
    have hh : 0 < atomMass F 0*(1+α) := by positivity
    apply (le_of_mul_le_mul_left (a:=atomMass F 0*(1+α)) _ hh)
    nlinarith only [h,h0]
  have next (k : ℕ) (hk : k+1<nAtoms F) : reconCost α F k < reconCost α F (k+1) := by
    rcases ha.eq_or_lt with h|h
    · subst α
      have hi : ∀ i, i<nAtoms F → ironedCost 0 F (sortedAtom F i) = sortedAtom F i := by
        intro i hi
        rw [hid i hi]
        have he (t : ℝ) : alphaVirtualCost 0 F t = t := by simp [alphaVirtualCost]
        apply le_antisymm
        · exact hz.upper id (fun _ _ _ _ h => h) (fun t _ => (he t).le) _ (hsat _ hi)
        · exact hz.lower id (fun _ _ _ _ h => h) (fun t _ => (he t).ge) _ (hsat _ hi)
      have hr (i : ℕ) (h : i<nAtoms F) : reconCost 0 F i = sortedAtom F i := by
        cases i with
        | zero => simpa [hi 0 h] using (bm2_recon_first hf le_rfl h).symm
        | succ i =>
          have step := bm2_recon_step hf (α:=0) le_rfl h
          rw [hi _ h] at step
          simp only [add_zero,one_mul,zero_mul,add_zero] at step
          exact (mul_left_cancel₀ (bm2_mass_pos hf h).ne' step).symm
      rw [hr k (by omega),hr (k+1) hk]
      exact ho.1 (show (⟨k,by omega⟩ : Fin (nAtoms F)) < ⟨k+1,hk⟩ from Nat.lt_succ_self _)
    · induction k with
      | zero =>
        apply bm2_reconNext hf ha hk
        rw [hid 1 hk]
        have hh : sortedAtom F 0 < sortedAtom F 1 :=
          ho.1 (show (⟨0,by omega⟩ : Fin (nAtoms F)) < ⟨1,hk⟩ from Nat.zero_lt_succ _)
        exact (mul_lt_mul_of_pos_left ((first (by omega)).trans_lt hh) (by linarith)).trans_le (hlo _ (hsat _ hk))
      | succ k ih =>
        have hk' : k+1<nAtoms F := by omega
        have hprev := ih hk'
        have hP : 0 < atomCum F k := by
          let : IsProbabilityMeasure F := hf.1
          exact ENNReal.toReal_pos ((hsat k (by omega)).trans_le (measure_mono (singleton_subset_iff.mpr self_mem_Iic))).ne' (measure_ne_top _ _)
        have hp := bm2_mass_pos hf hk'
        have hprod := mul_pos (mul_pos h hP) (sub_pos.mpr hprev)
        have he := bm2_recon_step hf ha hk'
        have zz : (1+α)*reconCost α F (k+1) < ironedCost α F (sortedAtom F (k+1)) := by
          apply lt_of_mul_lt_mul_left (a := atomMass F (k+1)) _ hp.le
          linarith only [he,hprod]
        apply bm2_reconNext hf ha hk
        apply zz.trans_le
        rw [hid _ hk',hid _ hk]
        exact hz.monotone (hsat _ hk') (hsat _ hk) (ho.1.monotone (show (⟨k+1,hk'⟩ : Fin (nAtoms F)) ≤ ⟨k+2,hk⟩ from Nat.le_succ _))
  intro i j hij
  have hstep : ∀ a, a+1<nAtoms F → reconCost α F a < reconCost α F (a+1) := next
  have step : StrictMonoOn (reconCost α F) (Set.Iio (nAtoms F)) :=
    strictMonoOn_of_lt_succ (by infer_instance) (fun k _ _ hk' => hstep k hk')
  exact step i.2 j.2 hij
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {F : Measure ℝ} {α : ℝ}

theorem bm2_new_apply (hf : IsFiniteSupport F) (U V : Set ℝ)
    (h : ∀ i : Fin (nAtoms F), reconCost α F i ∈ U ↔ sortedAtom F i ∈ V) :
    reconLaw α F U = F V := by
  classical
  conv_rhs => rw [bm37_enum_sum hf]
  rw [reconLaw,← Fin.sum_univ_eq_sum_range,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Measure.smul_apply,Measure.dirac_apply]
  by_cases hV : sortedAtom F i ∈ V
  · rw [indicator_of_mem hV,indicator_of_mem ((h i).mpr hV)]; rfl
  · rw [indicator_of_notMem hV,indicator_of_notMem (mt (h i).mp hV)]

theorem bm2_new_mass (hf : IsFiniteSupport F)
    (hord : StrictMono (fun i : Fin (nAtoms F) => reconCost α F i))
    {k : ℕ} (hk : k < nAtoms F) : reconLaw α F {reconCost α F k} = F {sortedAtom F k} := by
  let j : Fin (nAtoms F) := ⟨k,hk⟩
  apply bm2_new_apply (α:=α) hf
  intro i
  exact (hord.injective.eq_iff (a:=i) (b:=j)).trans ((bm37_sorted hf).1.injective.eq_iff (a:=i) (b:=j)).symm

theorem bm2_new_atoms (hf : IsFiniteSupport F)
    (hord : StrictMono (fun i : Fin (nAtoms F) => reconCost α F i)) :
    atoms (reconLaw α F) = (fun k => reconCost α F k) '' Iio (nAtoms F) := by
  classical
  ext t
  constructor
  · intro ht
    by_contra he
    have h (i : Fin (nAtoms F)) : reconCost α F i ∉ ({t} : Set ℝ) :=
      fun hi => he ⟨i.val,i.prop,hi⟩
    have hz := bm2_new_apply (α:=α) hf {t} ∅ (fun i => iff_of_false (h i) (notMem_empty _))
    change 0 < reconLaw α F {t} at ht
    simpa [hz] using ht
  · rintro ⟨k,hk,rfl⟩
    change 0 < reconLaw α F {reconCost α F k}
    rw [bm2_new_mass hf hord hk]
    exact (show sortedAtom F k ∈ atoms F from (bm37_sorted hf).2 ▸ mem_range_self (⟨k,hk⟩ : Fin (nAtoms F)))

set_option maxHeartbeats 1200000 in
theorem bm2_new_virtual (hf : IsFiniteSupport F) (hα : 0 ≤ α)
    (hord : StrictMono (fun i : Fin (nAtoms F) => reconCost α F i))
    {k : ℕ} (hk : k < nAtoms F) : alphaVirtualCost α (reconLaw α F) (reconCost α F k) =
      ironedCost α F (sortedAtom F k) := by
  classical
  let d := reconCost α F
  have hat := bm2_new_atoms (α:=α) hf hord
  cases k with
  | zero =>
    have hno : ¬∃ y ∈ atoms (reconLaw α F), y < d 0 := by
      rintro ⟨y,hy,hlt⟩
      obtain ⟨i,hi,rfl⟩ := hat ▸ hy
      exact (not_lt_of_ge (hord.monotone (show (⟨0,hk⟩ : Fin (nAtoms F)) ≤ ⟨i,hi⟩ from Nat.zero_le _))) hlt
    rw [bm2_recon_first hf hα hk]
    change alphaVirtualCost α (reconLaw α F) (d 0) = (1+α)*d 0
    simp [alphaVirtualCost,virtualCost,hno];ring
  | succ k =>
    let i : Fin (nAtoms F) := ⟨k,by omega⟩
    let j : Fin (nAtoms F) := ⟨k+1,hk⟩
    have hpred : IsGreatest {y | y ∈ atoms (reconLaw α F) ∧ y < d (k+1)} (d k) := by
      refine ⟨⟨?_,hord (a:=i) (b:=j) (show i < j from Nat.lt_succ_self _)⟩,?_⟩
      · rw [hat]
        exact ⟨k,i.prop,rfl⟩
      intro t ⟨ht,hlt⟩
      rw [hat] at ht
      obtain ⟨l,hl,rfl⟩ := ht
      let n : Fin (nAtoms F) := ⟨l,hl⟩
      have hnj : n < j := (hord.lt_iff_lt (a:=n) (b:=j)).mp hlt
      exact hord.monotone (a:=n) (b:=i) (show n ≤ i from Nat.le_of_lt_succ hnj)
    have hne : ∃ y ∈ atoms (reconLaw α F), y < d (k+1) := ⟨_,hpred.1⟩
    have hc : reconLaw α F (Iio (d (k+1))) = F (Iio (sortedAtom F (k+1))) := by
      apply bm2_new_apply (α:=α) hf
      intro n
      exact (hord.lt_iff_lt (a:=n) (b:=j)).trans ((bm37_sorted hf).1.lt_iff_lt (a:=n) (b:=j)).symm
    change alphaVirtualCost α (reconLaw α F) (d (k+1)) = _
    rw [alphaVirtualCost,virtualCost,if_pos hne,hpred.csSup_eq,hc,bm2_new_mass hf hord hk]
    rw [show (F (Iio (sortedAtom F (k+1)))).toReal = atomCum F k from (bm2_pred hf hk).2]
    change d (k+1)+α*(d (k+1)+(d (k+1)-d k)*atomCum F k/atomMass F (k+1)) = _
    field_simp [(bm2_mass_pos hf hk).ne']
    linear_combination -(bm2_recon_step hf hα hk)
end BilatMatch
end

section
open MeasureTheory BilatMatch
set_option maxHeartbeats 1000000 in
theorem bm37_closed_B2 (α : ℝ) (hα : 0 ≤ α) (μ : Measure ℝ) (hμ : IsFiniteSupport μ) :
    (∀ k k' : ℕ, k < k' → k' < nAtoms μ → reconCost α μ k < reconCost α μ k') ∧
    (∀ k < nAtoms μ, reconLaw α μ {reconCost α μ k} = μ {sortedAtom μ k}) ∧
    atoms (reconLaw α μ) = (fun k => reconCost α μ k) '' Set.Iio (nAtoms μ) ∧
    (∀ k < nAtoms μ, alphaVirtualCost α (reconLaw α μ) (reconCost α μ k) =
      ironedCost α μ (sortedAtom μ k)) := by
  have hs := bm2_reconstruct_strict (α:=α) hμ hα
  refine ⟨?_,fun k hk => bm2_new_mass (α:=α) (k:=k) hμ hs hk,bm2_new_atoms (α:=α) hμ hs,fun k hk => bm2_new_virtual (α:=α) (k:=k) hμ hα hs hk⟩
  intro k k' hlt hk'
  exact @hs ⟨k,lt_trans hlt hk'⟩ ⟨k',hk'⟩ hlt
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bmB3_mass_pos {F : Measure ℝ} (hf : IsFiniteSupport F) {k : ℕ} (hk : k < nAtoms F) :
    0 < atomMass F k := by
  let : IsProbabilityMeasure F := hf.1
  have hr := (bm37_sorted hf).2
  have hm : sortedAtom F k ∈ atoms F := hr ▸ mem_range_self (f:=fun i : Fin (nAtoms F) => sortedAtom F i) ⟨k,hk⟩
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)

theorem bmB3_cumulative {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α)
    (hknot : ∀ k < nAtoms F, minorantAt α F k ≤
      (∑ i ∈ Finset.range (k+1),atomMass F i * sortedAtom F i) + α*atomCum F k*sortedAtom F k) :
    ∀ k ≤ nAtoms F, reconCum α F k ≤ ∑ i ∈ Finset.range k, atomMass F i * sortedAtom F i := by
  intro k
  induction k with
  | zero => simp [reconCum]
  | succ k ih =>
    intro hn
    have hk : k < nAtoms F := hn
    have hp := bmB3_mass_pos hf hk
    have hc : 0 ≤ atomCum F k := ENNReal.toReal_nonneg
    let m := atomMass F k
    let b := α*atomCum F k
    let z := sortedAtom F k
    let d := reconCost α F k
    let c := ∑ i ∈ Finset.range k, atomMass F i*sortedAtom F i
    let r := reconCum α F k
    have hb : 0 ≤ b := mul_nonneg ha hc
    have hs : 0 < m+b := add_pos_of_pos_of_nonneg hp hb
    have hv := hknot k hk
    rw [Finset.sum_range_succ] at hv
    change minorantAt α F k ≤ c+m*z+b*z at hv
    have h1 : (m+b)*d = minorantAt α F k-r := by
      dsimp [d,reconCost,m,b,r]
      field_simp [(show atomMass F k + α*atomCum F k ≠ 0 from hs.ne')]
    have h2 : r ≤ c := ih hk.le
    rw [Finset.sum_range_succ]
    change r + m*d ≤ c+m*z
    apply (le_of_mul_le_mul_left _ hs)
    nlinarith [mul_le_mul_of_nonneg_left hv hp.le, mul_le_mul_of_nonneg_left h2 hb,
      congrArg (fun x : ℝ => m*x) h1]

theorem bmB3_recon_sum (F : Measure ℝ) (α : ℝ) (k : ℕ) :
    reconCum α F k = ∑ i ∈ Finset.range k, atomMass F i * reconCost α F i := by
  induction k with
  | zero => simp [reconCum]
  | succ k ih =>
    change reconCum α F k + atomMass F k*reconCost α F k = _
    rw [ih,Finset.sum_range_succ]
end BilatMatch
end

section
namespace BilatMatch

theorem bmB3_hinge_compare {n : ℕ} (p c d : ℕ → ℝ) (hp : ∀ k < n, 0 ≤ p k)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j)
    (hprefix : ∀ k ≤ n, ∑ i ∈ Finset.range k, p i*d i ≤ ∑ i ∈ Finset.range k, p i*c i)
    (x : ℝ) :
    ∑ i ∈ Finset.range n, p i*max (x-c i) 0 ≤ ∑ i ∈ Finset.range n, p i*max (x-d i) 0 := by
  classical
  let P := (Finset.range n).filter (fun k => c k < x)
  have ho : (∑ i ∈ Finset.range n, p i*max (x-c i) 0) = ∑ i ∈ P, p i*(x-c i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i < x
    · simp [h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  rw [ho]
  by_cases hne : P.Nonempty
  · let k := P.max' hne
    have hkt : k < n ∧ c k < x := by
      have h := (Finset.mem_filter.mp (P.max'_mem hne))
      exact ⟨Finset.mem_range.mp h.1,h.2⟩
    have he : P = Finset.range (k+1) := by
      ext i
      constructor
      · intro h
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (P.le_max' i h))
      · intro hi
        have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hik.trans_lt hkt.1),(hc i k hik hkt.1).trans_lt hkt.2⟩
    rw [he]
    have hkn : k+1 ≤ n := hkt.1
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), p i*(x-d i) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_le_sub_left (hprefix _ hkn) _
      _ ≤ ∑ i ∈ Finset.range (k+1), p i*max (x-d i) 0 := by
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _)
          (hp i ((Finset.mem_range.mp hi).trans_le hkn))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) (fun i hi _ =>
        mul_nonneg (hp i (Finset.mem_range.mp hi)) (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hp _ (Finset.mem_range.mp hi)) (le_max_right _ _)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bmB3_eval (F : Measure ℝ) (hf : IsFiniteSupport F) (v : ℕ → ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂(∑ i ∈ Finset.range (nAtoms F), F {sortedAtom F i} • Measure.dirac (v i))) =
      ∑ i ∈ Finset.range (nAtoms F), atomMass F i * f (v i) := by
  let : IsProbabilityMeasure F := hf.1
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _))]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,atomMass]

theorem bmB3_compare {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α)
    (hknot : ∀ k < nAtoms F, minorantAt α F k ≤
      (∑ i ∈ Finset.range (k+1),atomMass F i * sortedAtom F i) + α*atomCum F k*sortedAtom F k)
    (x : ℝ) : ∫ c, max (x-c) 0 ∂F ≤ ∫ c, max (x-c) 0 ∂reconLaw α F := by
  classical
  let v := sortedAtom F
  have hF : F = ∑ i ∈ Finset.range (nAtoms F), F {sortedAtom F i} • Measure.dirac (v i) := by
    exact (bm37_enum_sum hf).trans (Fin.sum_univ_eq_sum_range (fun i => F {sortedAtom F i} • Measure.dirac (v i)) _)
  calc
    _ = ∑ i ∈ Finset.range (nAtoms F), atomMass F i * max (x-v i) 0 := by
      conv_lhs => rw [hF]
      exact bmB3_eval F hf v _
    _ ≤ ∑ i ∈ Finset.range (nAtoms F), atomMass F i * max (x-reconCost α F i) 0 := by
      apply bmB3_hinge_compare
      · intro k hk
        exact (bmB3_mass_pos hf hk).le
      · intro i j hij hj
        exact (bm37_sorted hf).1.monotone (show (⟨i,hij.trans_lt hj⟩ : Fin (nAtoms F)) ≤ ⟨j,hj⟩ from hij)
      · intro k hk
        rw [←bmB3_recon_sum]
        exact bmB3_cumulative hf ha hknot k hk
    _ = _ := (bmB3_eval F hf (reconCost α F) (fun t => max (x-t) 0)).symm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bmB3_minorant_le_raw {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) {k : ℕ} (hk : k < nAtoms F) :
    minorantAt α F k ≤ (∑ i ∈ Finset.range (k+1), atomMass F i * sortedAtom F i) +
      α * atomCum F k * sortedAtom F k := by
  classical
  let : IsProbabilityMeasure F := hf.1
  rw [← bm2_raw_knot hf α hk]
  let g := cumCurve F (alphaVirtualCost α F)
  have hc : Continuous g := by
    unfold g cumCurve
    simp_rw [finsum_mem_eq_finite_toFinset_sum _ (bm_finite_atoms hf).1]
    fun_prop
  obtain ⟨b,hb⟩ := isCompact_Icc.bddBelow_image (K:=Icc (0:ℝ) 1) hc.continuousOn
  have hq : atomCum F k ∈ Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa [atomCum] using ENNReal.toReal_mono (b:=1) (by simp) (prob_le_one (μ:=F) (s:=Iic (sortedAtom F k)))⟩
  unfold minorantAt gcm
  apply csSup_le
  · exact ⟨b,fun _ => b,convexOn_const _ (convex_Icc 0 1),fun u hu => hb (mem_image_of_mem _ hu),rfl⟩
  · exact fun _ ⟨f,_,hm,he⟩ => he ▸ hm _ hq
end BilatMatch
end

section
open MeasureTheory Set BilatMatch

theorem bm37_closed_B3 (α : ℝ) (hα : 0 ≤ α) (μ : Measure ℝ) (hμ : IsFiniteSupport μ) (x : ℝ) :
    ∫ c, max (x - c) 0 ∂μ ≤ ∫ c, max (x - c) 0 ∂(reconLaw α μ) :=
  bmB3_compare hμ hα (fun _ hk => bmB3_minorant_le_raw hμ α hk) x
end

section
open MeasureTheory
open scoped ENNReal
namespace BilatMatch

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
open MeasureTheory Set
namespace BilatMatch

private theorem bm38_rightReal {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Ioi x) = ∑ y ∈ D, if x < y then μ.real {y} else 0 := by
  classical
  let P := D.filter (x < ·)
  have he : Ioi x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change x < t ↔ t ∈ D.filter (x < ·)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm38_finite_buyer_rent {μ : Measure ℝ} (hf : IsFiniteSupport μ) (q : ℝ → ℝ) :
    ∫ c, buyerRent (atoms μ) q c ∂μ = ∫ c, (c - virtualValue μ c) * q c ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms μ := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂μ, t ∈ D := by simpa [D] using ha
  let Δ := fun x => (succIn (atoms μ) x - x) * q x
  have hrep (c : ℝ) : buyerRent (atoms μ) q c = ∑ z ∈ D, if z < c then Δ z else 0 := by
    unfold buyerRent
    rw [if_pos hs]
    let P := D.filter (· < c)
    have he : {z | z ∈ atoms μ ∧ z < c} = (P : Set ℝ) := by ext t; simp [P,D]
    rw [he, finsum_mem_eq_finite_toFinset_sum _ P.finite_toSet]
    rw [Finset.finite_toSet_toFinset]
    exact Finset.sum_filter _ _
  have hcoef (c : ℝ) (hc : c ∈ D) :
      μ.real (Ioi c) * Δ c = μ.real {c} * ((c - virtualValue μ c) * q c) := by
    have hcm : 0 < μ {c} := ((show c ∈ atoms μ from (hD ▸ hc)) : _)
    have hprob : (μ {c}).toReal ≠ 0 := (ENNReal.toReal_pos hcm.ne' (measure_ne_top _ _)).ne'
    by_cases hlow : ∃ y ∈ atoms μ, c < y
    · simp only [virtualValue, if_pos hlow, sub_sub_cancel, Δ, succIn, measureReal_def]
      field_simp
    · have hz : μ.real (Ioi c) = 0 := by
        rw [bm38_rightReal hfull]
        apply Finset.sum_eq_zero
        intro y hy
        exact if_neg fun hyc => hlow ⟨y,hD ▸ hy,hyc⟩
      simp [virtualValue, hlow, hz]
  rw [bm38_int_atoms hfull, bm38_int_atoms hfull]
  simp_rw [hrep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←hcoef c hc, bm38_rightReal hfull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c < i <;> simp [h]

theorem bm38_finite_buyer_virtual {μ : Measure ℝ} (hf : IsFiniteSupport μ)
    (α : ℝ) (q : ℝ → ℝ) :
    ∫ c, ((1+α)*c*q c - α*buyerRent (atoms μ) q c) ∂μ =
      ∫ c, alphaVirtualValue α μ c * q c ∂μ := by
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂μ, t ∈ hs.toFinset := by simpa using ha
  have hint (f : ℝ → ℝ) : Integrable f μ := by
    have h := IntegrableOn.finset (μ := μ) (s := hs.toFinset) (f := f)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h
  rw [integral_sub (hint _) (hint _), integral_const_mul, bm38_finite_buyer_rent hf q,
    ←integral_const_mul, ←integral_sub (hint _) (hint _)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by unfold alphaVirtualValue; ring

theorem bm38_virtual_value_bound {μ : Measure ℝ}
    {α : ℝ} (hα : 0 ≤ α) (c : ℝ) : alphaVirtualValue α μ c ≤ (1+α)*c := by
  have h : virtualValue μ c ≤ c := by
    unfold virtualValue
    split
    · rename_i hn
      exact sub_le_self _ (div_nonneg (mul_nonneg
        (sub_nonneg.mpr (le_csInf hn (fun _ ht => ht.2.le))) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    · exact le_rfl
  unfold alphaVirtualValue
  linarith [mul_le_mul_of_nonneg_left h hα]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm37_gcm_convex {g : ℝ → ℝ} (hc : Continuous g) : ConvexOn ℝ (Icc 0 1) (gcm g) := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddBelow_image hc.continuousOn
  let H (q : ℝ) := {y | ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) f ∧ (∀ u ∈ Icc (0 : ℝ) 1, f u ≤ g u) ∧ y = f q}
  have hne (q : ℝ) : (H q).Nonempty :=
    ⟨b,fun _ => b,convexOn_const _ (convex_Icc _ _),(fun u hu => hb ⟨u,hu,rfl⟩),rfl⟩
  have hub {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : BddAbove (H q) :=
    ⟨g q,fun _ ⟨f,hf,hfg,he⟩ => he ▸ hfg q hq⟩
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  apply csSup_le (hne _)
  rintro _ ⟨f,hf,hfg,rfl⟩
  apply (hf.2 hx hy ha hb hab).trans
  exact add_le_add (smul_le_smul_of_nonneg_left (le_csSup (hub hx) ⟨f,hf,hfg,rfl⟩) ha)
    (smul_le_smul_of_nonneg_left (le_csSup (hub hy) ⟨f,hf,hfg,rfl⟩) hb)

theorem bm37_iron_mono {F : Measure ℝ} (hF : IsFiniteSupport F) (s : ℝ → ℝ) :
    MonotoneOn (iron F s) (atoms F) := by
  classical
  let : IsProbabilityMeasure F := hF.1
  let C := gcm (cumCurve F s)
  have hcc : Continuous (cumCurve F s) := by
    have he : cumCurve F s = fun q => ∑ x ∈ (bm_finite_atoms hF).1.toFinset,
        s x * min (F {x}).toReal (max 0 (q - (F (Iio x)).toReal)) := by
      funext q
      exact finsum_mem_eq_finite_toFinset_sum _ (bm_finite_atoms hF).1
    rw [he]
    fun_prop
  have hc : ConvexOn ℝ (Icc 0 1) C := bm37_gcm_convex hcc
  have hin (A : Set ℝ) : (F A).toReal ∈ Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono (b := 1) (by simp) (prob_le_one (μ:=F))⟩
  have hdiff (x : ℝ) : (F {x}).toReal = (F (Iic x)).toReal - (F (Iio x)).toReal := by
    simpa [measureReal_def, Iic_sdiff_Iio_same] using
      measureReal_sdiff (μ := F) (s₁ := Iic x) (s₂ := Iio x) Iio_subset_Iic_self measurableSet_Iio
  have hinc {x : ℝ} (hx : x ∈ atoms F) : (F (Iio x)).toReal < (F (Iic x)).toReal := by
    have hpos : 0 < (F {x}).toReal := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
    linarith [hdiff x]
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · rfl
  have hmid := ENNReal.toReal_mono (measure_ne_top F (Iio y)) (measure_mono (Iic_subset_Iio.mpr hlt))
  change (C _ - C _) / _ ≤ (C _ - C _) / _
  rw [hdiff x,hdiff y]
  rcases hmid.eq_or_lt with he|h
  · rw [he]
    exact hc.slope_mono_adjacent (hin _) (hin _) (he ▸ hinc hx) (hinc hy)
  · exact (hc.slope_mono_adjacent (hin _) (hin _) (hinc hx) h).trans
      (hc.slope_mono_adjacent (hin _) (hin _) h (hinc hy))
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm37_prob_finite {F : Measure ℝ} (hF : IsFiniteSupport F) (α : ℝ) :
    IsFiniteSupport (reconLaw α F) := by
  classical
  let : IsProbabilityMeasure F := hF.1
  let T := (Finset.range (nAtoms F)).image (reconCost α F)
  have hnull : (reconLaw α F) (T : Set ℝ)ᶜ = 0 := by
    rw [reconLaw, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have h : reconCost α F k ∈ T := Finset.mem_image_of_mem _ hk
    simp only [Measure.smul_apply,Measure.dirac_apply,Set.indicator_of_notMem (show reconCost α F k ∉ (T : Set ℝ)ᶜ from fun he => he h),smul_zero]
  refine ⟨⟨?_⟩,T,hnull⟩
  have h := bm37_sorted hF
  rw [reconLaw,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,← Fin.sum_univ_eq_sum_range]
  let M := (bm_finite_atoms hF).1.toFinset
  have hsum : ∑ i : Fin (nAtoms F), F {sortedAtom F i} = ∑ x ∈ M, F {x} := by
    apply Finset.sum_bij (fun (i : Fin (nAtoms F)) _ => sortedAtom F i)
    · intro i _
      exact (bm_finite_atoms hF).1.mem_toFinset.mpr (h.2 ▸ mem_range_self i)
    · exact fun _ _ _ _ he => h.1.injective he
    · intro x hx
      have : x ∈ range (fun i : Fin (nAtoms F) => sortedAtom F i) := h.2 ▸ (bm_finite_atoms hF).1.mem_toFinset.mp hx
      obtain ⟨i,rfl⟩ := this
      exact ⟨i,Finset.mem_univ _,rfl⟩
    · intros; rfl
  rw [hsum,sum_measure_singleton]
  exact (prob_compl_eq_zero_iff (by exact M.measurableSet)).mp (by simpa [M,← mem_ae_iff] using (bm_finite_atoms hF).2)

theorem bm37_recon_weak (α : ℝ) (hα : 0 ≤ α) {F : Measure ℝ} (hF : IsFiniteSupport F) :
    IsAlphaWeaklyRegular α (reconLaw α F) (atoms (reconLaw α F)) (alphaVirtualCost α (reconLaw α F)) := by
  obtain ⟨hord,_,ha,hv⟩ := bm37_closed_B2 α hα F hF
  have hsorted := bm37_sorted hF
  have hm := bm37_iron_mono hF (alphaVirtualCost α F)
  refine ⟨Or.inl ⟨bm37_prob_finite hF α,rfl,rfl⟩,?_⟩
  intro x hx y hy hxy
  obtain ⟨k,hk,rfl⟩ := ha ▸ hx.1
  obtain ⟨l,hl,rfl⟩ := ha ▸ hy.1
  rw [hv k hk,hv l hl]
  have hkl : k ≤ l := le_of_not_gt (fun h => (not_lt_of_ge hxy) (hord l k h hk))
  let a : Fin (nAtoms F) := ⟨k,hk⟩
  let b : Fin (nAtoms F) := ⟨l,hl⟩
  exact hm (hsorted.2 ▸ mem_range_self a) (hsorted.2 ▸ mem_range_self b) (hsorted.1.monotone (show a ≤ b from hkl))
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
open MeasureTheory Set
namespace BilatMatch

theorem bm37_couple (α : ℝ) (hα : 0 ≤ α) {F : Measure ℝ} (hF : IsFiniteSupport F) :
    ∃ f : ℝ → ℝ, MeasurePreserving f F (reconLaw α F) ∧
      StrictMonoOn f (atoms F) ∧ (∀ x ∈ atoms F, alphaVirtualCost α (reconLaw α F) (f x) = ironedCost α F x) := by
  classical
  let v := fun i : Fin (nAtoms F) => sortedAtom F i
  let r := fun i : Fin (nAtoms F) => reconCost α F i
  have h := bm37_sorted hF
  let f (x : ℝ) := if he : ∃ i, v i = x then r he.choose else 0
  have hv i : f (v i) = r i := by
    have he : ∃ j, v j = v i := ⟨i,rfl⟩
    simp only [f,dif_pos he]
    exact congrArg r (h.1.injective he.choose_spec)
  have hm : Measurable f := by
    apply measurable_of_measurable_on_compl_finite (range v) (finite_range v)
    have he : (range v)ᶜ.domRestrict f = fun _ => 0 := by
      funext x
      exact dif_neg (show ¬∃ j, v j = x.val from x.property)
    rw [he];exact measurable_const
  have hmap : F.map f = reconLaw α F := by
    conv_lhs => rw [bm37_enum_sum hF]
    rw [Measure.map_finset_sum' hm.aemeasurable,reconLaw,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [Measure.map_smul,Measure.map_dirac' hm]
    exact congrArg (fun t => F {v i} • Measure.dirac t) (hv i)
  obtain ⟨horder,_,_,hiron⟩ := bm37_closed_B2 α hα F hF
  refine ⟨f,⟨hm,hmap⟩,?_,?_⟩
  · intro x hx y hy hlt
    obtain ⟨i,rfl⟩ := h.2 ▸ hx
    obtain ⟨j,rfl⟩ := h.2 ▸ hy
    change f (v i) < f (v j)
    rw [hv,hv]
    exact horder i j (h.1.lt_iff_lt.mp hlt) j.2
  · intro x hx
    obtain ⟨i,rfl⟩ := h.2 ▸ hx
    change alphaVirtualCost α (reconLaw α F) (f (v i)) = _
    rw [hv];exact hiron i i.2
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

end ReportTranslation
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
open MeasureTheory Set
namespace BilatMatch

theorem bm35_int_atoms {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ = ∑ t ∈ D, μ.real {t} * f t := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hfull, smul_eq_mul] using
    (setIntegral_finset (μ := μ) D (IntegrableOn.finset (f := f)))

private theorem bm35_leftReal {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Iio x) = ∑ y ∈ D, if y < x then μ.real {y} else 0 := by
  classical
  let P := D.filter (· < x)
  have he : Iio x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change t < x ↔ t ∈ D.filter (· < x)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm35_finite_seller_rent {μ : Measure ℝ} (hf : IsFiniteSupport μ) (q : ℝ → ℝ) :
    ∫ c, sellerRent (atoms μ) q c ∂μ = ∫ c, (virtualCost μ c - c) * q c ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms μ := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂μ, t ∈ D := by simpa [D] using ha
  let Δ := fun x => (x - predIn (atoms μ) x) * q x
  have hrep (c : ℝ) : sellerRent (atoms μ) q c = ∑ z ∈ D, if c < z then Δ z else 0 := by
    unfold sellerRent
    rw [if_pos hs]
    let P := D.filter (c < ·)
    have he : {z | z ∈ atoms μ ∧ c < z} = (P : Set ℝ) := by ext t; simp [P,D]
    rw [he, finsum_mem_eq_finite_toFinset_sum _ P.finite_toSet]
    rw [Finset.finite_toSet_toFinset]
    exact Finset.sum_filter _ _
  have hcoef (c : ℝ) (hc : c ∈ D) :
      μ.real (Iio c) * Δ c = μ.real {c} * ((virtualCost μ c - c) * q c) := by
    have hcm : 0 < μ {c} := ((show c ∈ atoms μ from (hD ▸ hc)) : _)
    have hprob : (μ {c}).toReal ≠ 0 := (ENNReal.toReal_pos hcm.ne' (measure_ne_top _ _)).ne'
    by_cases hlow : ∃ y ∈ atoms μ, y < c
    · simp only [virtualCost, if_pos hlow, add_sub_cancel_left, Δ, predIn, measureReal_def]
      field_simp
    · have hz : μ.real (Iio c) = 0 := by
        rw [bm35_leftReal hfull]
        apply Finset.sum_eq_zero
        intro y hy
        exact if_neg fun hyc => hlow ⟨y,hD ▸ hy,hyc⟩
      simp [virtualCost, hlow, hz]
  rw [bm35_int_atoms hfull, bm35_int_atoms hfull]
  simp_rw [hrep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←hcoef c hc, bm35_leftReal hfull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < c <;> simp [h]

theorem bm35_finite_seller_virtual {μ : Measure ℝ} (hf : IsFiniteSupport μ)
    (α : ℝ) (q : ℝ → ℝ) :
    ∫ c, ((1+α)*c*q c + α*sellerRent (atoms μ) q c) ∂μ =
      ∫ c, alphaVirtualCost α μ c * q c ∂μ := by
  have : IsProbabilityMeasure μ := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂μ, t ∈ hs.toFinset := by simpa using ha
  have hint (f : ℝ → ℝ) : Integrable f μ := by
    have h := IntegrableOn.finset (μ := μ) (s := hs.toFinset) (f := f)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h
  rw [integral_add (hint _) (hint _), integral_const_mul, bm35_finite_seller_rent hf q,
    ←integral_const_mul, ←integral_add (hint _) (hint _)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by unfold alphaVirtualCost; ring

end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_interval_pos_sample {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {a b : ℝ}
    (hla : l ≤ a) (hab : a < b) (hbu : b ≤ u) :
    ∃ t ∈ Ioo a b, 0 < f t := by
  have hsub : Ioo a b ⊆ Ioo l u := fun t ht => ⟨hla.trans_lt ht.1, ht.2.trans_le hbu⟩
  let μ := (volume : Measure ℝ).restrict (Ioo l u)
  have hz : μ {t | ¬ 0 < f t} = 0 := ae_iff.mp hF.2.2.2.1
  by_contra! h
  have hs : Ioo a b ⊆ {t | ¬ 0 < f t} := fun t ht => not_lt.mpr (h t ht)
  have hh := measure_mono_null hs hz
  change (volume.restrict (Ioo l u)) (Ioo a b) = 0 at hh
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hh
  linarith

theorem bm38_interval_cost_ge {F : Measure ℝ} {α l u : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hF : IsRegularIntervalLaw F l u f)
    (hm : MonotoneOn (intervalAlphaCost α F l f) (Ico l u)) {c : ℝ} (hc : c ∈ Ico l u) :
    (1 + α) * c ≤ intervalAlphaCost α F l f c := by
  by_cases hc0 : c ≤ l
  · simp [intervalAlphaCost,hc0]
  by_contra! h
  let v := intervalAlphaCost α F l f c
  have ha : 0 < 1 + α := by linarith
  have hv : v / (1 + α) < c := (div_lt_iff₀ ha).mpr (by simpa [v,mul_comm] using h)
  obtain ⟨t,ht,hf⟩ := bm38_interval_pos_sample hF (le_max_left l (v / (1 + α)))
    (max_lt (not_le.mp hc0) hv) hc.2.le
  have hlt := (le_max_left l (v / (1 + α))).trans_lt ht.1
  have hvg := (le_max_right l (v / (1 + α))).trans_lt ht.1
  have htc := hm (show t ∈ Ico l u from ⟨hlt.le,ht.2.trans hc.2⟩) hc ht.2.le
  have hscore : (1 + α) * t ≤ intervalAlphaCost α F l f t := by
    simp only [intervalAlphaCost,if_neg (not_le.mpr hlt),le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg hα ENNReal.toReal_nonneg) hf.le
  have hv' := (div_lt_iff₀ ha).mp hvg
  change _ ≤ v at htc
  linarith [hscore.trans htc, mul_comm t (1 + α)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm38_interval_of_full_closed {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {D : Set ℝ} (hd : IsClosed D) (hfull : F Dᶜ = 0) :
    Icc l u ⊆ D := by
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun c => ENNReal.ofReal (f c)
  have hz : (ν.withDensity ρ) Dᶜ = 0 := by
    rw [hF.2.2.2.2, Measure.add_apply] at hfull
    exact (add_eq_zero.mp hfull).2
  have hν := withDensity_absolutelyContinuous' (μ:=ν) hF.2.1.ennreal_ofReal.aemeasurable
    (hF.2.2.2.1.mono (fun _ ht => (ENNReal.ofReal_pos.mpr ht).ne'))
  have hvol : volume (Dᶜ ∩ Ioo l u) = 0 := by
    simpa [ν,Measure.restrict_apply hd.measurableSet.compl] using hν hz
  have hempty := (hd.isOpen_compl.inter isOpen_Ioo).eq_empty_of_measure_zero hvol
  rw [← closure_Ioo hF.1.ne]
  apply hd.closure_subset_iff.mpr
  intro x hx
  by_contra hn
  have := (show x ∈ Dᶜ ∩ Ioo l u from ⟨hn,hx⟩)
  simpa [hempty] using this

theorem bm38_interval_witness {F : Measure ℝ} {α : ℝ} {D : Set ℝ}
    (hF : IsRegularIntervalSeller α F) (hD : IsNaturalDomain F D) :
    ∃ l u f, IsRegularIntervalLaw F l u f ∧ D = Icc l u ∧
      MonotoneOn (intervalAlphaCost α F l f) (Ico l u) := by
  obtain ⟨l,u,f,hF,hm⟩ := hF
  rcases hD with ⟨hf,_⟩ | ⟨a,b,g,hg,rfl⟩
  · exact (bm_not_regular_finite hf hF).elim
  · exact ⟨l,u,f,hF,Set.Subset.antisymm
      (bm38_interval_of_full_closed hg isClosed_Icc (mem_ae_iff.mp (bm_interval_ae hF)))
      (bm38_interval_of_full_closed hF isClosed_Icc (mem_ae_iff.mp (bm_interval_ae hg))),hm⟩

theorem bm38_interval_ae_Ico {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : ∀ᵐ c ∂F, c ∈ Ico l u := by
  rw [hF.2.2.2.2,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hF.1]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2⟩)

theorem bm38_interval_cost_measurable {F : Measure ℝ} {l u α : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : Measurable (intervalAlphaCost α F l f) := by
  let : IsProbabilityMeasure F := hF.2.2.1
  have hC : Monotone (fun t : ℝ => (F (Iic t)).toReal) := fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Iic_subset_Iic.mpr h))
  apply Measurable.ite measurableSet_Iic
  · exact measurable_const.mul measurable_id
  · exact (measurable_const.mul measurable_id).add ((measurable_const.mul hC.measurable).div hF.2.1)
end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace BilatMatch

theorem bm38_seller_IC_envelope {l u : ℝ} (hlu : l < u) {U q : ℝ → ℝ}
    {K : ℝ≥0} (hK : ∀ x ∈ Icc l u, |q x| ≤ K)
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, U r + (r-t) * q r ≤ U t)
    {c : ℝ} (hc : c ∈ Icc l u) :
    U c = U u + sellerRent (Icc l u) q c := by
  have diffBound {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
      U x - U y ≤ K * |x-y| := by
    have h := hic y hy x hx
    have h' := neg_le_abs ((x-y)*q x)
    rw [abs_mul] at h'
    have h'' := mul_le_mul_of_nonneg_left (hK x hx) (abs_nonneg (x-y))
    linarith [mul_comm (K : ℝ) |x-y|]
  have hlip : LipschitzOnWith K U (uIcc c u) := by
    rw [uIcc_of_le hc.2, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    have hx' : x ∈ Icc l u := ⟨hc.1.trans hx.1,hx.2⟩
    have hy' : y ∈ Icc l u := ⟨hc.1.trans hy.1,hy.2⟩
    refine abs_le.mpr ⟨?_,diffBound hx' hy'⟩
    have h := diffBound hy' hx'
    rw [abs_sub_comm y x] at h
    linarith
  have hac := hlip.absolutelyContinuousOnInterval
  have he : ∫ t in c..u, deriv U t = ∫ t in c..u, -q t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hac.ae_differentiableAt, volume.ae_ne u] with x hd hxu hx
    rw [uIoc_of_le hc.2] at hx
    have hxd : x ∈ Icc l u := ⟨hc.1.trans hx.1.le,hx.2⟩
    have hh : DifferentiableAt ℝ U x := hd (by simpa [uIcc_of_le hc.2] using (show x ∈ Icc c u from ⟨hx.1.le,hx.2⟩))
    have hmin : IsLocalMin (fun y => U y + y * q x) x := by
      filter_upwards [Icc_mem_nhds (hc.1.trans_lt hx.1) (lt_of_le_of_ne hx.2 hxu)] with y hy
      linarith [hic y hy x hxd]
    have hd' := hh.hasDerivAt.add ((hasDerivAt_id x).mul_const (q x))
    have h0 := hmin.deriv_eq_zero
    have heq : deriv (fun y => U y + y * q x) x = deriv U x + 1 * q x := hd'.deriv
    linarith
  have hs := hac.integral_deriv_eq_sub
  rw [he, intervalIntegral.integral_neg] at hs
  rw [sellerRent, if_neg (Icc_infinite hlu).not_finite, csSup_Icc hlu.le]
  linarith
end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_expected_interval_rent {F : Measure ℝ} [IsFiniteMeasure F] {l u : ℝ} (hlu : l < u)
    (hsupp : ∀ᵐ c ∂F, c ∈ Icc l u) {q : ℝ → ℝ} (hq : Measurable q)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ c, |q c| ≤ K) :
    Integrable (sellerRent (Icc l u) q) F ∧
    ∫ c, sellerRent (Icc l u) q c ∂F =
    ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let ν := (volume : Measure ℝ).restrict (Icc l u)
  let g (c t : ℝ) := if c ≤ t then q t else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then q p.2 else 0)
    exact (hq.comp measurable_snd).ite (measurableSet_le measurable_fst measurable_snd) measurable_const
  have hg : Integrable (Function.uncurry g) (F.prod ν) := by
    let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Icc l u)) from inferInstance
    exact (integrable_const K).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p => by
      change |if p.1 ≤ p.2 then q p.2 else 0| ≤ K
      split <;> simp_all)
  have hrow : sellerRent (Icc l u) q =ᵐ[F] fun c => ∫ t, g c t ∂ν := by
      filter_upwards [hsupp] with c hc
      rw [sellerRent,if_neg (Set.Icc_infinite hlu).not_finite,csSup_Icc hlu.le,
        intervalIntegral.integral_of_le hc.2, ← integral_Icc_eq_integral_Ioc]
      change _ = ∫ t, (Ici c).indicator q t ∂volume.restrict (Icc l u)
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      congr 2
      ext t
      constructor
      · intro ht
        exact ⟨ht.1,hc.1.trans ht.1,ht.2⟩
      · intro ht
        exact ⟨ht.1,ht.2.2⟩
  refine ⟨hg.integral_prod_left.congr hrow.symm, ?_⟩
  calc
    _ = ∫ c, ∫ t, g c t ∂ν ∂F := integral_congr_ae hrow
    _ = ∫ t, ∫ c, g c t ∂F ∂ν := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change (∫ c, (Iic t).indicator (fun _ => q t) c ∂F) = _
        rw [integral_indicator_const _ measurableSet_Iic]
        rfl

end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_virtual_premium {F : Measure ℝ} {l u α : ℝ} {f q : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (hq : Measurable q) {K : ℝ} (hb : ∀ c, |q c| ≤ K) :
    let premium := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
    Integrable premium F ∧
    ∫ c, premium c ∂F = α * ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let : IsProbabilityMeasure F := hF.2.2.1
  let C (t : ℝ) := (F (Iic t)).toReal
  have hC : Monotone C := fun a b h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Iic_subset_Iic.mpr h))
  have hC1 (t : ℝ) : C t ≤ 1 := by
    change (F (Iic t)).toReal ≤ 1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)
  let p := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun x => ENNReal.ofReal (f x)
  have hρ : Measurable ρ := hF.2.1.ennreal_ofReal
  have hfin : ∀ᵐ t ∂ν, ρ t < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Ioo l u)) from inferInstance
  have hCint : Integrable (fun t => C t * q t) ν := by
    refine (integrable_const K).mono' (hC.measurable.mul hq).aestronglyMeasurable (ae_of_all _ ?_)
    intro t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ C t from ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hC1 t)).trans (hb t)
  have heq : (fun t => (ρ t).toReal • p t) =ᵐ[ν] (fun t => α * (C t * q t)) := by
    filter_upwards [hF.2.2.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hti
    dsimp [p,ρ,C]
    rw [ENNReal.toReal_ofReal ht.le,intervalAlphaCost,if_neg (not_le.mpr hti.1)]
    field_simp [ht.ne']
    <;> ring
  have hintD : Integrable p (ν.withDensity ρ) :=
    (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable hfin).mpr
      ((hCint.const_mul α).congr heq.symm)
  have hintA : Integrable p (F {l} • Measure.dirac l) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  have hFce : F = F {l} • Measure.dirac l + ν.withDensity ρ := hF.2.2.2.2
  change Integrable p F ∧ _
  refine ⟨(hFce.symm ▸ (hintA.add_measure hintD) : Integrable p F), ?_⟩
  change (∫ c, p c ∂F) = _
  calc
    _ = ∫ c, p c ∂(F {l} • Measure.dirac l + ν.withDensity ρ) :=
      congrArg (fun μ : Measure ℝ => ∫ c, p c ∂μ) hFce
    _ = ∫ t, (ρ t).toReal • p t ∂ν := by
      rw [integral_add_measure hintA hintD, integral_smul_measure, integral_dirac,
        integral_withDensity_eq_integral_toReal_smul hρ hfin]
      simp [p,intervalAlphaCost]
    _ = ∫ t, α * (C t * q t) ∂ν := integral_congr_ae heq
    _ = _ := by rw [integral_const_mul]; dsimp only [ν,C]; rw [restrict_Ioo_eq_restrict_Icc]
end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace BilatMatch

/-- The contribution of an arbitrary truthful seller equals her negative virtual cost,
less the multiplier times the truthful utility of her highest type. -/
theorem bm38_interval_seller_score {F : Measure ℝ} {α l u : ℝ} {f q p : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (hq : Measurable q) {K : ℝ≥0}
    (hb : ∀ c, |q c| ≤ K)
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, -(t*q r) - p r ≤ -(t*q t) - p t) :
    Integrable (fun t => intervalAlphaCost α F l f t * q t) F ∧
    (∫ t, -(t*q t) + α*p t ∂F) =
      -(∫ t, intervalAlphaCost α F l f t * q t ∂F) - α * (-(u*q u)-p u) := by
  let : IsProbabilityMeasure F := hF.2.2.1
  have hsupp : ∀ᵐ t ∂F, t ∈ Icc l u := by
    have he := hF.2.2.2.2
    rw [he, ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure _ _
      simp [hF.1.le]
    · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2.le⟩)
  let base := fun t => t*q t
  let rent := sellerRent (Icc l u) q
  let prem := fun t => (intervalAlphaCost α F l f t - (1 + α)*t)*q t
  let topU := -(u*q u)-p u
  have hbase : Integrable base F := by
    apply (integrable_const ((|l| + |u|)*(K : ℝ))).mono' (measurable_id.mul hq).aestronglyMeasurable
    filter_upwards [hsupp] with t ht
    change |t*q t| ≤ _
    rw [abs_mul]
    apply mul_le_mul _ (hb t) (abs_nonneg _) (by positivity)
    exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs l,abs_nonneg u],
      by linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
  have ⟨hrent,hrent_eq⟩ := bm38_expected_interval_rent hF.1 hsupp hq K.coe_nonneg hb
  have ⟨hprem,hprem_eq⟩ := bm38_virtual_premium (α:=α) hF hq hb
  have hsum : (fun t => (1+α) * base t + prem t) = (fun t => intervalAlphaCost α F l f t * q t) := by
    ext t
    simp [base,prem]
    ring
  have hps (t : ℝ) (ht : t ∈ Icc l u) : p t = -base t - rent t - topU := by
    have hu := bm38_seller_IC_envelope hF.1 (U:= fun c => -(c*q c)-p c) (q:=q) (K:=K)
      (fun c _ => hb c) (fun t ht r hr => by linarith [hic t ht r hr]) ht
    dsimp [base,rent,topU] at *
    linarith
  refine ⟨hsum ▸ (hbase.const_mul (1 + α)).add hprem, ?_⟩
  have horig : (fun t => -(t*q t) + α*p t) =ᵐ[F]
      (fun t => -((1+α)*base t) - α*rent t - α*topU) := by
    filter_upwards [hsupp] with t ht
    rw [hps t ht]
    dsimp [base]
    ring
  rw [integral_congr_ae horig,← hsum]
  change Integrable rent F at hrent
  change Integrable prem F at hprem
  have h1 : Integrable (fun t => -((1+α)*base t)) F := (hbase.const_mul (1+α)).neg
  have h2 : Integrable (fun t => α*rent t) F := hrent.const_mul α
  have h12 : Integrable (fun t => -((1+α)*base t) - α*rent t) F := h1.sub h2
  rw [integral_sub h12 (integrable_const (α*topU)), integral_sub h1 h2, integral_neg,
    integral_add (hbase.const_mul (1+α)) hprem, integral_const,probReal_univ,one_smul]
  simp only [integral_const_mul]
  change (∫ t, prem t ∂F) = _ at hprem_eq
  change (∫ t, rent t ∂F) = _ at hrent_eq
  rw [hprem_eq,hrent_eq]
  dsimp [topU]
  ring
end BilatMatch
end

section
open MeasureTheory Set
open scoped NNReal
namespace BilatMatch

def BM38Flat (D : Set ℝ) (z q : ℝ → ℝ) : Prop :=
  ∀ t ∈ D, ∀ r ∈ D, z t = z r → q t = q r

structure BM38Buyer (α : ℝ) (F : Measure ℝ) (D : Set ℝ) (z : ℝ → ℝ) : Prop where
  meas : Measurable z
  int : Integrable z F
  mono : MonotoneOn z D
  bound : ∀ t ∈ D, z t ≤ (1+α)*t
  comp : ∀ q p : ℝ → ℝ, MonotoneOn q D →
    (∀ t ∈ D, ∀ r ∈ D, t*q r - p r ≤ t*q t - p t) → (∀ t ∈ D, 0 ≤ t*q t-p t) →
    (∫ t, t*q t + α*p t ∂F) ≤ ∫ t, z t*q t ∂F
  eqAt : ∀ q : ℝ → ℝ, BM38Flat D z q →
    (∫ t, t*q t + α*buyerEnvelopePay D q t ∂F) = ∫ t, z t*q t ∂F

structure BM38Seller (α H : ℝ) (F : Measure ℝ) (D : Set ℝ) (z : ℝ → ℝ) : Prop where
  meas : Measurable z
  int : Integrable z F
  mono : MonotoneOn z D
  bound : ∀ t ∈ D, (1+α)*t ≤ z t
  comp : ∀ (q p : ℝ → ℝ) (K : ℝ≥0), Measurable q → (∀ t, |q t| ≤ K) → (∀ t, 0 ≤ q t) → AntitoneOn q D →
    (∀ t ∈ D, ∀ r ∈ D, -(t*q r)-p r ≤ -(t*q t)-p t) → (∀ t ∈ D, 0 ≤ -(t*q t)-p t) →
    (∫ t, -(t*q t) + α*p t ∂F) ≤ -(∫ t, z t*q t ∂F)
  eqAt : ∀ (q : ℝ → ℝ) (K : ℝ≥0), Measurable q → (∀ t, |q t| ≤ K) → AntitoneOn q D →
    BM38Flat D z q → (∀ t ∈ D, z t = H → q t = 0) →
    (∫ t, -(t*q t) + α*sellerEnvelopePay D q t ∂F) = -(∫ t, z t*q t ∂F)

theorem bm38_int_finite {F : Measure ℝ} (hf : IsFiniteSupport F) (g : ℝ → ℝ) : Integrable g F := by
  let : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have h := IntegrableOn.finset (μ := F) (s := hs.toFinset) (f := g)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h

theorem bm38_make_buyer {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α) :
    ∃ z : ℝ → ℝ, BM38Buyer α F (atoms F) z := by
  obtain ⟨z,hz⟩ := bm38_finite_iron hf (alphaVirtualValue α F)
  have hmono : Monotone fun t : ℝ => (1+α)*t := fun _ _ hab => mul_le_mul_of_nonneg_left hab (by linarith)
  have henv (q : ℝ → ℝ) : (∫ t, t*q t + α*buyerEnvelopePay (atoms F) q t ∂F) =
      ∫ t, alphaVirtualValue α F t*q t ∂F := by
    rw [← bm38_finite_buyer_virtual hf α]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold buyerEnvelopePay; ring
  refine ⟨z,hz.measurable,bm38_int_finite hf _, hz.monotone,
    hz.upper _ (hmono.monotoneOn _) (fun t _ => bm38_virtual_value_bound ha t), ?_,?_⟩
  · intro q p hqm hic hir
    apply le_trans _ (hz.ironing q hqm)
    rw [← henv]
    apply integral_mono_ae (bm38_int_finite hf _) (bm38_int_finite hf _)
    filter_upwards [(bm_finite_atoms hf).2] with t ht
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ha
    have hu := bm6_buyer_rent_le _ (bm_finite_atoms hf).1 q (fun v => v*q v-p v) hir
      (fun v hv r hr _ => by linarith [hic v hv r hr]) t ht
    unfold buyerEnvelopePay
    linarith
  · intro q hflat
    exact (henv q).trans (hz.exactAt q hflat)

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
open scoped NNReal
namespace BilatMatch

theorem bm38_make_interval_seller {F : Measure ℝ} {l u α H : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (ha : 0 ≤ α)
    (hm : MonotoneOn (intervalAlphaCost α F l f) (Ico l u)) (hH : (1+α)*u ≤ H) :
    ∃ z : ℝ → ℝ, BM38Seller α H F (Icc l u) z := by
  let : IsProbabilityMeasure F := hF.2.2.1
  let τ := intervalAlphaCost α F l f
  let z (t : ℝ) := if t < u then min H (τ t) else H
  have hz (t : ℝ) (ht : t ∈ Ico l u) : z t = min H (τ t) := if_pos ht.2
  have hze (t : ℝ) : z t ≤ H := by
    by_cases ht : t < u <;> simp [z,ht]
  have hraw (t : ℝ) (ht : t ∈ Icc l u) : (1+α)*t ≤ z t := by
    by_cases h : t < u
    · rw [hz t ⟨ht.1,h⟩]
      apply le_min
      · exact (mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hH
      · exact bm38_interval_cost_ge ha hF hm ⟨ht.1,h⟩
    · rw [show z t = H from if_neg h]
      exact (mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hH
  have hzm : Measurable z := (measurable_const.min (bm38_interval_cost_measurable hF)).ite measurableSet_Iio measurable_const
  have hbound (t : ℝ) (ht : t ∈ Icc l u) : |z t| ≤ |H|+|(1+α)*l| := by
    have hl := (mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 1+α)).trans (hraw t ht)
    exact abs_le.mpr ⟨by linarith [neg_le_abs ((1+α)*l),abs_nonneg H],
      by linarith [hze t,le_abs_self H,abs_nonneg ((1+α)*l)]⟩
  have hzi : Integrable z F := Integrable.of_bound hzm.aestronglyMeasurable _
    ((bm_interval_ae hF).mono fun t ht => hbound t ht)
  have hziq {q : ℝ → ℝ} {K : ℝ≥0} (hq : Measurable q) (hK : ∀ t, |q t| ≤ K) :
      Integrable (fun t => z t*q t) F := by
    apply Integrable.of_bound (hzm.mul hq).aestronglyMeasurable ((|H|+|(1+α)*l|)*K)
    filter_upwards [bm_interval_ae hF] with t ht
    change |z t*q t| ≤ (|H|+|(1+α)*l|)*K
    rw [abs_mul]
    exact mul_le_mul (hbound t ht) (hK t) (abs_nonneg _) (by positivity)
  refine ⟨z,hzm,hzi,?_,hraw,?_,?_⟩
  · intro t ht r hr htr
    by_cases h : r < u
    · rw [hz t ⟨ht.1,htr.trans_lt h⟩, hz r ⟨hr.1,h⟩]
      exact min_le_min_left H (hm ⟨ht.1,htr.trans_lt h⟩ ⟨hr.1,h⟩ htr)
    · change z t ≤ ite _ _ _
      rw [if_neg h]
      exact hze t
  · intro q p K hq hK hn _ hic hir
    have h := bm38_interval_seller_score (α:=α) hF hq hK hic
    rw [h.2]
    apply le_trans (sub_le_self _ (mul_nonneg ha (hir u ⟨hF.1.le,le_rfl⟩)))
    apply neg_le_neg
    apply integral_mono_ae (hziq hq hK) h.1
    filter_upwards [bm38_interval_ae_Ico hF] with t ht
    exact mul_le_mul_of_nonneg_right ((hz t ht).trans_le (min_le_right _ _)) (hn t)
  · intro q K hq hK hanti _ hquit
    have hic := bm_interval_seller_ic hF.1 q hanti
    have h := bm38_interval_seller_score (α:=α) hF hq hK (fun t ht r hr => hic t r ht hr)
    rw [h.2]
    have hut : -(u*q u) - sellerEnvelopePay (Icc l u) q u = 0 := by
      simp [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite hF.1).not_finite,csSup_Icc hF.1.le]
    rw [hut,mul_zero,sub_zero]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [bm38_interval_ae_Ico hF] with t ht
    by_cases ht' : τ t ≤ H
    · change τ t*q t = z t*q t
      rw [hz t ht,min_eq_right ht']
    · have htop := (hz t ht).trans (min_eq_left (le_of_not_ge ht'))
      rw [hquit t ⟨ht.1,ht.2.le⟩ htop]
      simp
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm38_canonical_spec (J : Market B S) (hJ : J.IsValid) (rank : Set (B × S) → ℕ)
    (w : Set (B × S) → ℝ) : IsCanonicalMax J rank w (canonicalMax J rank w) := by
  classical
  let F := J.family.toFinset
  have hF : F.Nonempty := by simpa [F] using hJ.family_nonempty
  obtain ⟨P,hP,hw⟩ := F.exists_max_image w hF
  let T := F.filter (fun M => w M = w P)
  have hT : T.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨Q,hQ,hc⟩ := T.exists_min_image Set.ncard hT
  let V := T.filter (fun M => M.ncard = Q.ncard)
  have hV : V.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨hQ,rfl⟩⟩
  obtain ⟨R,hR,hr⟩ := V.exists_min_image rank hV
  have hRT := (Finset.mem_filter.mp hR).1
  have hRF := (Finset.mem_filter.mp hRT).1
  have hwR := (Finset.mem_filter.mp hRT).2
  have hcR := (Finset.mem_filter.mp hR).2
  apply Classical.epsilon_spec (p := IsCanonicalMax J rank w)
  refine ⟨R,by simpa [F] using hRF, ?_, ?_, ?_⟩
  · intro M hM
    simpa [hwR] using hw M (by simpa [F] using hM)
  · intro M hM hwt
    rw [hcR]
    exact hc M (Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩)
  · intro M hM hwt hct
    exact hr M (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩,hct.trans hcR⟩)

omit [Fintype B] [Fintype S] in
theorem bm38_canonical_unique (I : Market B S) (rank : Set (B×S) → ℕ) (hr : IsTieOrder I rank)
    {w : Set (B×S) → ℝ} {M N : Set (B×S)}
    (hm : IsCanonicalMax I rank w M) (hn : IsCanonicalMax I rank w N) : M = N := by
  have hw := le_antisymm (hm.2.1 N hn.1) (hn.2.1 M hm.1)
  have hc := le_antisymm (hm.2.2.1 N hn.1 hw) (hn.2.2.1 M hm.1 hw.symm)
  exact hr hm.1 hn.1 (le_antisymm (hm.2.2.2 N hn.1 hw hc.symm) (hn.2.2.2 M hm.1 hw.symm hc))

theorem bm38_canonical_positive (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ)
    (g : B × S → ℝ) {e : B × S} (he : e ∈ canonicalMax I rank (fun M => ∑ᶠ a ∈ M, g a)) : 0 < g e := by
  classical
  let w := fun M : Set (B × S) => ∑ᶠ a ∈ M, g a
  let M := canonicalMax I rank w
  have hm := bm38_canonical_spec I hI rank w
  let N := M \ {e}
  have hsub : N ⊂ M := Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset,fun heq => by
    have hne : e ∉ N := by simp [N]
    exact hne (heq ▸ he)⟩
  have hn := hI.family_downward M hm.1 N hsub.le
  have hsum : w M = w N + g e := by
    simp only [w,finsum_mem_eq_toFinset_sum]
    have hset : M.toFinset = insert e N.toFinset := by
      ext a
      by_cases ha : a = e
      · simpa [ha] using he
      · simp [N,ha]
    rw [hset,Finset.sum_insert (by simp [N]),add_comm]
    congr 2
    ext a
    simp
  have hw := hm.2.1 N hn
  by_contra! h
  have heq : w N = w M := by linarith
  exact (Set.ncard_lt_ncard hsub).not_ge (hm.2.2.1 N hn heq)

theorem bm38_canonical_fiber {X : Type*} [MeasurableSpace X] (I : Market B S) (hI : I.IsValid)
    (rank : Set (B×S) → ℕ) (hr : IsTieOrder I rank) (w : X → Set (B×S) → ℝ)
    (hw : ∀ M, Measurable (fun θ => w θ M)) (M : Set (B×S)) :
    MeasurableSet {θ | canonicalMax I rank (w θ) = M} := by
  classical
  let good (N : Set (B×S)) (θ : X) := w θ N ≤ w θ M ∧
    (w θ N = w θ M → M.ncard ≤ N.ncard) ∧ (w θ N = w θ M → N.ncard = M.ncard → rank M ≤ rank N)
  have he : {θ | canonicalMax I rank (w θ) = M} =
      {θ | M ∈ I.family} ∩ ⋂ N : I.family, {θ | good N θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · intro heq
      have hh := bm38_canonical_spec I hI rank (w θ)
      rw [heq] at hh
      exact ⟨hh.1,fun N => ⟨hh.2.1 N N.prop,hh.2.2.1 N N.prop,hh.2.2.2 N N.prop⟩⟩
    · rintro ⟨hM,hg⟩
      exact bm38_canonical_unique I rank hr (bm38_canonical_spec I hI rank _) ⟨hM,
        fun N hN => (hg ⟨N,hN⟩).1,fun N hN => (hg ⟨N,hN⟩).2.1,fun N hN => (hg ⟨N,hN⟩).2.2⟩
  rw [he]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun N => ?_)
  have heq := measurableSet_eq_fun (hw N) (hw M)
  have hle := measurableSet_le (hw N) (hw M)
  have himp (P : Prop) : MeasurableSet {θ | w θ N = w θ M → P} := by
    by_cases hh : P
    · simp [hh]
    · have he : {θ | w θ N = w θ M → P} = {θ | w θ N = w θ M}ᶜ := by
        ext θ
        simp [hh]
      rw [he]
      exact heq.compl
  exact hle.inter ((himp _).inter (himp _))

theorem bm38_canonical_edge_meas {X : Type*} [MeasurableSpace X] (I : Market B S) (hI : I.IsValid)
    (rank : Set (B×S) → ℕ) (hr : IsTieOrder I rank) (w : X → Set (B×S) → ℝ)
    (hw : ∀ M, Measurable (fun θ => w θ M)) (e : B × S) :
    MeasurableSet {θ | e ∈ canonicalMax I rank (w θ)} := by
  classical
  have he : {θ | e ∈ canonicalMax I rank (w θ)} =
      ⋃ N : {N : Set (B×S) // e ∈ N}, {θ | canonicalMax I rank (w θ) = N.val} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun he => ⟨⟨_,he⟩,rfl⟩,fun ⟨N,hN⟩ => hN ▸ N.prop⟩
  rw [he]
  exact MeasurableSet.iUnion fun N => bm38_canonical_fiber I hI rank hr w hw N
end BilatMatch
end

section
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
/-- If the old winner gets the largest possible weight increment, it still wins, even on ties. -/
private theorem stable_winner (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ)
    (hi : IsTieOrder I rank) (f g : Set (B×S) → ℝ) (δ : ℝ)
    (hall : ∀ N ∈ I.family, g N ≤ f N + δ)
    (hwin : g (canonicalMax I rank f) = f (canonicalMax I rank f) + δ) :
    canonicalMax I rank f = canonicalMax I rank g := by
  let M := canonicalMax I rank f
  let N := canonicalMax I rank g
  have hm := bm38_canonical_spec I hI rank f
  have hn := bm38_canonical_spec I hI rank g
  have hf : f N = f M := by
    have h₁ : g M ≤ g N := hn.2.1 M hm.1
    have h₂ := hall N hn.1
    have h₃ : f N ≤ f M := hm.2.1 N hn.1
    change g M = f M + δ at hwin
    linarith
  have hg : g M = g N := by
    apply le_antisymm (hn.2.1 M hm.1)
    change g M = f M + δ at hwin
    linarith only [hf,hwin,hall N hn.1]
  have hc : M.ncard = N.ncard := le_antisymm (hm.2.2.1 N hn.1 hf) (hn.2.2.1 M hm.1 hg)
  exact hi hm.1 hn.1 (le_antisymm (hm.2.2.2 N hn.1 hf hc.symm) (hn.2.2.2 M hm.1 hg hc))

open Classical in
private theorem increment_formula {K : Type*} (M : Set (B×S)) (k : B×S → K) (i : K)
    (hunique : ∀ e ∈ M, ∀ e' ∈ M, k e = k e' → e = e')
    (θ θ' : Profile B S) (δ : ℝ)
    (hdiff : ∀ e : B×S, θ'.1 e.1 - θ'.2 e.2 =
      (θ.1 e.1 - θ.2 e.2) + (if k e = i then δ else 0)) :
    matchingGFT M θ' = matchingGFT M θ + if ∃ e ∈ M, k e = i then δ else 0 := by
  classical
  simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib]
  congr 1
  split_ifs with he
  · obtain ⟨a,ha,hka⟩ := he
    rw [Finset.sum_eq_single a,if_pos hka]
    · intro b hb hba
      exact if_neg fun h => hba (hunique b (by simpa using hb) a ha (h.trans hka.symm))
    · intro hn
      exact (hn (by simpa using ha)).elim
  · apply Finset.sum_eq_zero
    intro a ha
    exact if_neg fun h => he ⟨a,by simpa using ha,h⟩

open Classical in
theorem bm38_keep_edge (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ) (hi : IsTieOrder I rank)
    (e : B×S) (θ θ' : Profile B S) {K : Type*} (k : B×S → K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hunique : ∀ M ∈ I.family, ∀ a ∈ M, ∀ b ∈ M, k a = k b → a = b)
    (hdiff : ∀ a : B×S, θ'.1 a.1 - θ'.2 a.2 =
      (θ.1 a.1 - θ.2 a.2) + (if k a = k e then δ else 0))
    (he : e ∈ firstBestMatching I rank θ) : e ∈ firstBestMatching I rank θ' := by
  let f := fun M => matchingGFT M θ
  let g := fun M => matchingGFT M θ'
  change e ∈ canonicalMax I rank f at he
  change e ∈ canonicalMax I rank g
  rw [← stable_winner I hI rank hi f g δ]
  · exact he
  · intro M hM
    change matchingGFT M θ' ≤ matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff]
    split_ifs <;> linarith
  · let M := canonicalMax I rank f
    have hM := (bm38_canonical_spec I hI rank f).1
    change matchingGFT M θ' = matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff, if_pos ⟨e, he, rfl⟩]

end BilatMatch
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
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

structure BM38Rule (I : Market B S) where
  valid : I.IsValid
  rank : Set (B × S) → ℕ
  ranked : IsTieOrder I rank
  buy : B → ℝ → ℝ
  sell : S → ℝ → ℝ
  mb : ∀ i, Measurable (buy i)
  ms : ∀ j, Measurable (sell j)
namespace BM38Rule
variable {I : Market B S} (R : BM38Rule I)
def score (θ : Profile B S) : Profile B S := bmMapProfile R.buy R.sell θ
noncomputable def matched (θ : Profile B S) := firstBestMatching I R.rank (R.score θ)
noncomputable def mech : Mechanism I where
  alloc := fun θ _ => R.matched θ
  alloc_mem := fun θ _ => (bm38_canonical_spec I R.valid R.rank _).1
  alloc_meas := by
    intro e
    have hm (M : Set (B × S)) : Measurable fun θ => matchingGFT M (R.score θ) := by
      classical
      simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
      exact Finset.measurable_sum _ fun a _ => ((R.mb a.1).comp ((measurable_pi_apply _).comp measurable_fst)).sub
        ((R.ms a.2).comp ((measurable_pi_apply _).comp measurable_snd))
    exact (bm38_canonical_edge_meas I R.valid R.rank R.ranked _ hm e).preimage measurable_fst
  pay := fun _ _ => 0
  pay_meas := fun _ => measurable_const
open Classical in
theorem edge (θ : Profile B S) (e : B × S) : R.mech.x e θ = if e ∈ R.matched θ then 1 else 0 := by
  by_cases he : e ∈ R.matched θ <;> simp [Mechanism.x,mech,he]

theorem positive (θ : Profile B S) {e : B × S} (he : e ∈ R.matched θ) :
    R.sell e.2 (θ.2 e.2) < R.buy e.1 (θ.1 e.1) :=
  sub_pos.mp (bm38_canonical_positive I R.valid R.rank
    (fun a => R.buy a.1 (θ.1 a.1) - R.sell a.2 (θ.2 a.2)) he)

theorem edge_buy (θ : Profile B S) (i : B) (j : S) {t r : ℝ} (h : R.buy i t ≤ R.buy i r)
    (he : (i,j) ∈ R.matched (updateBuyer θ i t)) : (i,j) ∈ R.matched (updateBuyer θ i r) := by
  classical
  apply bm38_keep_edge I R.valid R.rank R.ranked (i,j) _ _ Prod.fst (R.buy i r-R.buy i t) (sub_nonneg.mpr h)
    (fun M hM a ha b hb eq => (R.valid.family_matching M hM).2 a ha b hb (.inl eq)) _ he
  intro a
  by_cases h' : a.1 = i
  · obtain ⟨k,s⟩ := a
    dsimp at h'
    subst k
    simp [score, bmMapProfile, updateBuyer]
  · simp [score,bmMapProfile,updateBuyer,h']

theorem edge_sell (θ : Profile B S) (i : B) (j : S) {t r : ℝ} (h : R.sell j t ≤ R.sell j r)
    (he : (i,j) ∈ R.matched (updateSeller θ j r)) : (i,j) ∈ R.matched (updateSeller θ j t) := by
  classical
  apply bm38_keep_edge I R.valid R.rank R.ranked (i,j) _ _ Prod.snd (R.sell j r-R.sell j t) (sub_nonneg.mpr h)
    (fun M hM a ha b hb eq => (R.valid.family_matching M hM).2 a ha b hb (.inr eq)) _ he
  intro a
  by_cases h' : a.2 = j
  · obtain ⟨b,s⟩ := a
    dsimp at h'
    subst s
    simp [score, bmMapProfile, updateSeller]
  · simp [score,bmMapProfile,updateSeller,h']

theorem xB_mono (θ : Profile B S) (i : B) {t r : ℝ} (h : R.buy i t ≤ R.buy i r) :
    R.mech.xB i (updateBuyer θ i t) ≤ R.mech.xB i (updateBuyer θ i r) := by
  classical
  simp only [Mechanism.xB,tsum_fintype,R.edge]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : (i,j) ∈ R.matched (updateBuyer θ i t)
  · simp [he,R.edge_buy θ i j h he]
  · rw [if_neg he]
    split <;> norm_num

theorem xS_mono (θ : Profile B S) (j : S) {t r : ℝ} (h : R.sell j t ≤ R.sell j r) :
    R.mech.xS j (updateSeller θ j r) ≤ R.mech.xS j (updateSeller θ j t) := by
  classical
  simp only [Mechanism.xS,tsum_fintype,R.edge]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : (i,j) ∈ R.matched (updateSeller θ j r)
  · simp [he,R.edge_sell θ i j h he]
  · rw [if_neg he]
    split <;> norm_num

end BM38Rule
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm38_prob_type (hI : I.IsValid) : IsProbabilityMeasure (typeMeasure I) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  unfold typeMeasure
  infer_instance

theorem bm38_x_abs (A : Mechanism I) (e : B × S) (θ : Profile B S) : |A.x e θ| ≤ 1 := by
  unfold Mechanism.x
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)

theorem bm38_xB_abs (A : Mechanism I) (i : B) (θ : Profile B S) : |A.xB i θ| ≤ Fintype.card S := by
  simp only [Mechanism.xB,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun j _ => bm38_x_abs A (i,j) θ))

theorem bm38_xS_abs (A : Mechanism I) (j : S) (θ : Profile B S) : |A.xS j θ| ≤ Fintype.card B := by
  simp only [Mechanism.xS,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bm38_x_abs A (i,j) θ))

theorem bm38_interimB_meas (A : Mechanism I) (hI : I.IsValid) (i : B) : Measurable (A.interimXB i) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateBuyer p.2 i p.1 := by
    unfold updateBuyer
    fun_prop
  exact ((bm_meas_xB A i).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimS_meas (A : Mechanism I) (hI : I.IsValid) (j : S) : Measurable (A.interimXS j) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateSeller p.2 j p.1 := by
    unfold updateSeller
    fun_prop
  exact ((bm_meas_xS A j).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimB_abs (A : Mechanism I) (hI : I.IsValid) (i : B) (t : ℝ) :
    |A.interimXB i t| ≤ Fintype.card S := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXB,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xB i (updateBuyer θ i t))
      (ae_of_all _ fun θ => bm38_xB_abs A i _)

theorem bm38_interimS_abs (A : Mechanism I) (hI : I.IsValid) (j : S) (t : ℝ) :
    |A.interimXS j t| ≤ Fintype.card B := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXS,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xS j (updateSeller θ j t))
      (ae_of_all _ fun θ => bm38_xS_abs A j _)

theorem bm38_updateB_int (A : Mechanism I) (hI : I.IsValid) (i : B) (t : ℝ) :
    Integrable (fun θ => A.xB i (updateBuyer θ i t)) (typeMeasure I) := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  apply Integrable.of_bound ((bm_meas_xB A i).comp (bm_meas_updateB i t)).aestronglyMeasurable (Fintype.card S)
  exact ae_of_all _ fun θ => bm38_xB_abs A i _

theorem bm38_updateS_int (A : Mechanism I) (hI : I.IsValid) (j : S) (t : ℝ) :
    Integrable (fun θ => A.xS j (updateSeller θ j t)) (typeMeasure I) := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  apply Integrable.of_bound ((bm_meas_xS A j).comp (bm_meas_updateS j t)).aestronglyMeasurable (Fintype.card B)
  exact ae_of_all _ fun θ => bm38_xS_abs A j _
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
namespace BM38Rule
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (R : BM38Rule I)

theorem qB (i : B) {t r : ℝ} (h : R.buy i t ≤ R.buy i r) :
    R.mech.interimXB i t ≤ R.mech.interimXB i r := integral_mono
  (bm38_updateB_int _ R.valid _ _) (bm38_updateB_int _ R.valid _ _) (fun θ => R.xB_mono θ i h)

theorem qS (j : S) {t r : ℝ} (h : R.sell j t ≤ R.sell j r) :
    R.mech.interimXS j r ≤ R.mech.interimXS j t := integral_mono
  (bm38_updateS_int _ R.valid _ _) (bm38_updateS_int _ R.valid _ _) (fun θ => R.xS_mono θ j h)

theorem qB_flat (D : Set ℝ) (i : B) : BM38Flat D (R.buy i) (R.mech.interimXB i) :=
  fun _ _ _ _ h => le_antisymm (R.qB i h.le) (R.qB i h.ge)

theorem qS_flat (D : Set ℝ) (j : S) : BM38Flat D (R.sell j) (R.mech.interimXS j) :=
  fun _ _ _ _ h => le_antisymm (R.qS j h.ge) (R.qS j h.le)

theorem qS_quit {D : B ⊕ S → Set ℝ} {H : ℝ} (hdom : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D)
    (hb : ∀ i t, t ∈ D (.inl i) → R.buy i t < H) (j : S) (r : ℝ) (hr : R.sell j r = H) :
    R.mech.interimXS j r = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  unfold Mechanism.xS
  rw [tsum_fintype]
  apply Finset.sum_eq_zero
  intro i _
  rw [R.edge,if_neg]
  intro ht
  have hh := R.positive (updateSeller θ j r) ht
  simp only [updateSeller,Function.update_self,hr] at hh
  exact (hb i (θ.1 i) (hθ.1 i)).not_ge hh.le

end BM38Rule
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm38_natural_all (I : Market B S) (hI : I.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, IsNaturalDomain (I.law u) (D u)) : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D := by
  apply bm_joint_ae I hI (fun i t => t ∈ D (.inl i)) (fun j t => t ∈ D (.inr j))
  all_goals
    intro z
    first | have he := hD (.inl z) | have he := hD (.inr z)
    rcases he with ⟨hf,he⟩ | ⟨l,u,f,hr,he⟩
    · exact he ▸ (bm_finite_atoms hf).2
    · exact he ▸ (bm_interval_ae hr)

theorem bm38_natural_int {F : Measure ℝ} {D : Set ℝ} (hD : IsNaturalDomain F D) :
    Integrable (id : ℝ → ℝ) F := by
  rcases hD with ⟨hf,_⟩|⟨l,u,f,hr,_⟩
  · exact bm38_int_finite hf _
  · let : IsProbabilityMeasure F := hr.2.2.1
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (|l|+|u|)
    filter_upwards [bm_interval_ae hr] with t ht
    change |t| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs l,abs_nonneg u],
      by linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm37_finite_scores {F : Measure ℝ} (hf : IsFiniteSupport F) {α : ℝ} (ha : 0 ≤ α) (H : ℝ) :
    ∃ z : ℝ → ℝ, BM38Iron F (alphaVirtualCost α F) z ∧ BM38Seller α H F (atoms F) z := by
  obtain ⟨z,hz⟩ := bm38_finite_iron hf (alphaVirtualCost α F)
  have hmono : Monotone fun t : ℝ => (1+α)*t := fun _ _ hab => mul_le_mul_of_nonneg_left hab (by linarith)
  have henv (q : ℝ → ℝ) : (∫ t, -(t*q t) + α*sellerEnvelopePay (atoms F) q t ∂F) =
      -(∫ t, alphaVirtualCost α F t*q t ∂F) := by
    rw [← bm35_finite_seller_virtual hf α,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold sellerEnvelopePay; ring
  refine ⟨z,hz,hz.measurable,bm38_int_finite hf _, hz.monotone,
    hz.lower _ (hmono.monotoneOn _) (fun t _ => bm38_virtual_cost_bound ha t), ?_,?_⟩
  · intro q p K hq hk hn hqm hic hir
    have him := hz.ironing (fun t => -q t) (fun i hi j hj hij => neg_le_neg (hqm hi hj hij))
    simp_rw [mul_neg,integral_neg] at him
    apply le_trans _ him
    rw [← henv]
    apply integral_mono_ae (bm38_int_finite hf _) (bm38_int_finite hf _)
    filter_upwards [(bm_finite_atoms hf).2] with t ht
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ha
    have hu := bm6_seller_rent_le _ (bm_finite_atoms hf).1 q (fun v => -(v*q v)-p v) hir
      (fun v hv r hr _ => by linarith [hic v hv r hr]) t ht
    unfold sellerEnvelopePay
    linarith
  · intro q _ _ _ _ hflat _
    exact (henv q).trans (congrArg Neg.neg (hz.exactAt q hflat))
theorem bm37_paired {F : Measure ℝ} {α H : ℝ} (hα : 0 ≤ α) {D : Set ℝ} (hD : IsNaturalDomain F D)
    (hs : IsFiniteSupport F ∨ IsRegularIntervalSeller α F) (hH : ∀ t ∈ D, (1+α)*t < H) :
    ∃ V : Set ℝ, ∃ s t g : ℝ → ℝ, IsNaturalDomain (regularize α F) V ∧ BM38Seller α H F D s ∧
      BM38Seller α H (regularize α F) V t ∧ MeasurePreserving g F (regularize α F) ∧
      ∀ᵐ x ∂F, t (g x) = s x := by
  classical
  by_cases hf : IsFiniteSupport F
  · rw [regularize,if_pos hf]
    have he := bm_buyer_atoms_domain hf hD
    subst D
    let G := reconLaw α F
    have hr := bm37_prob_finite hf α
    obtain ⟨s,hz,hs⟩ := bm37_finite_scores hf hα H
    obtain ⟨t,ht,ht'⟩ := bm37_finite_scores hr hα H
    obtain ⟨g,hg,_,hlink⟩ := bm37_couple α hα hf
    have hm : MonotoneOn (alphaVirtualCost α G) (atoms G) := by
      apply (bm37_recon_weak α hα hf).2.mono
      intro y hy
      exact ⟨hy,lt_of_lt_of_le hy (measure_mono (singleton_subset_iff.mpr (Set.self_mem_Ici (a := y))))⟩
    have hup := ht.upper _ hm (fun _ _ => le_refl _)
    have hlo := ht.lower _ hm (fun _ _ => le_refl _)
    refine ⟨atoms G,s,t,g,Or.inl ⟨hr,rfl⟩,hs,ht',hg,?_⟩
    filter_upwards [(bm_finite_atoms hf).2,hg.quasiMeasurePreserving.tendsto_ae (bm_finite_atoms hr).2] with x hx hmg
    exact (le_antisymm (hup _ hmg) (hlo _ hmg)).trans ((hlink _ hx).trans (bm37_iron_eq hf hz hx))
  · rw [regularize,if_neg hf]
    obtain ⟨l,u,f,hr,he,hm⟩ := bm38_interval_witness (hs.resolve_left hf) hD
    subst D
    obtain ⟨s,hs⟩ := bm38_make_interval_seller hr hα hm (hH _ (right_mem_Icc.mpr hr.1.le)).le
    exact ⟨_,s,s,id,hD,hs,hs,MeasurePreserving.id _,ae_of_all _ (fun _ => rfl)⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
namespace BM38Rule
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (R : BM38Rule I)

open Classical in
theorem incidence_sum (θ : Profile B S) {M : Set (B×S)} (hm : M ∈ I.family) :
    (∑ e : I.edges, if e.val ∈ M then R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2) else 0) =
      matchingGFT M (R.score θ) := by
  classical
  let g := fun e : B×S => R.buy e.1 (θ.1 e.1)-R.sell e.2 (θ.2 e.2)
  change (∑ e : I.edges, if e.val ∈ M then g e else 0) = ∑ᶠ a ∈ M, g a
  rw [← Finset.sum_subtype I.edges.toFinset (p := fun e => e ∈ I.edges) (by simp) (fun e => if e ∈ M then g e else 0),
    ← Finset.sum_filter, finsum_mem_eq_toFinset_sum]
  congr 1
  ext a
  simp only [Finset.mem_filter,Set.mem_toFinset]
  exact ⟨And.right,fun ha => ⟨(R.valid.family_matching M hm).1 ha,ha⟩⟩

open Classical in
theorem payoff_max (A : Mechanism I) (θ : Profile B S) :
    (∑ e : I.edges, (R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2))*A.x e θ) ≤
    ∑ e : I.edges, (R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2))*R.mech.x e θ := by
  classical
  let g := fun e : I.edges => R.buy e.1.1 (θ.1 e.1.1) - R.sell e.1.2 (θ.2 e.1.2)
  let E := fun e : I.edges => {ω | e.val ∈ A.alloc θ ω}
  let F := fun e : I.edges => (E e).indicator (fun _ : unitInterval => g e)
  have hm (e : I.edges) : MeasurableSet (E e) := (A.alloc_meas e).preimage (measurable_const.prodMk measurable_id)
  have hint (e : I.edges) : Integrable (F e) := (integrable_const (g e)).indicator (hm e)
  have he (e : I.edges) : g e*A.x e θ = ∫ ω, F e ω := by
    rw [integral_indicator_const _ (hm e)]
    exact mul_comm _ _
  have hspec := bm38_canonical_spec I R.valid R.rank (fun M => matchingGFT M (R.score θ))
  have hr (ω : unitInterval) : ∑ e : I.edges, F e ω ≤ matchingGFT (R.matched θ) (R.score θ) := by
    change (∑ e : I.edges, if e.val ∈ A.alloc θ ω then _ else 0) ≤ _
    rw [R.incidence_sum θ (A.alloc_mem θ ω)]
    exact hspec.2.1 _ (A.alloc_mem θ ω)
  have hw : (∑ e : I.edges, g e * R.mech.x e θ) = matchingGFT (R.matched θ) (R.score θ) := by
    simp_rw [R.edge, mul_ite, mul_one, mul_zero]
    exact R.incidence_sum _ hspec.1
  change (∑ e : I.edges, g e*A.x e θ) ≤ ∑ e : I.edges, g e*R.mech.x e θ
  simp_rw [he]
  rw [←integral_finsetSum Finset.univ (fun i _ => hint i), hw]
  exact (integral_mono (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const _) hr).trans_eq (by simp)
end BM38Rule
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
open MeasureTheory Set
namespace BilatMatch
theorem bm38_resample_marginal {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ) :
    MeasurePreserving upd (ν.prod μ) μ := by
  have step := ev.prod (MeasurePreserving.id μ)
  refine ⟨mu,?_⟩
  rw [← step.map_eq,Measure.map_map mu step.measurable]
  exact sel.map_eq

theorem bm38_weighted_interim_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ)
    (fixval : ∀ t θ, eval (upd (t,θ)) = t) (g : ℝ → ℝ) (hg : Measurable g) (q : X → ℝ)
    (hq : Measurable q) (hi : Integrable (fun θ => g (eval θ) * q θ) μ) :
    ∫ θ, g (eval θ) * q θ ∂μ = ∫ t, g t * (∫ θ, q (upd (t,θ)) ∂μ) ∂ν := by
  have h := bm38_resample_marginal eval upd ev mu sel
  let f (x : X) := g (eval x)*q x
  have m : Measurable f := (hg.comp ev.measurable).mul hq
  have hi' := (h.integrable_comp m.aestronglyMeasurable).mpr hi
  change (∫ θ, f θ ∂μ) = _
  calc
    _ = ∫ p, f (upd p) ∂ν.prod μ := by
      conv_lhs => rw [← h.map_eq]
      exact integral_map h.measurable.aemeasurable m.aestronglyMeasurable
    _ = ∫ t, ∫ θ, f (upd (t,θ)) ∂μ ∂ν := integral_prod _ hi'
    _ = _ := by simp_rw [f,fixval,integral_const_mul]

private theorem no_edge {B S : Type*} {I : Market B S} (hI : I.IsValid) (A : Mechanism I) (θ : Profile B S)
    {e : B × S} (he : e ∉ I.edges) : A.x e θ = 0 := by
  have hh : {ω : unitInterval | e ∈ A.alloc θ ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω h => he ((hI.family_matching _ (A.alloc_mem θ ω)).1 h)
  simp [Mechanism.x,hh]
open Classical in
theorem bm38_weight_split {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (hI : I.IsValid)
    (A : Mechanism I) (θ : Profile B S) (b : B → ℝ) (s : S → ℝ) :
    ∑ e : I.edges, (b e.1.1 - s e.1.2)*A.x e θ = (∑ i, b i * A.xB i θ) - ∑ j, s j * A.xS j θ := by
  classical
  let f (e : B × S) := (b e.1-s e.2)*A.x e θ
  have sub : Function.support f ⊆ I.edges := by
    intro e h
    by_contra hn
    exact h (by simp [f,no_edge hI A θ hn])
  calc
    _ = ∑ e : B × S, f e := by
      simpa only [tsum_fintype] using (tsum_subtype_eq_of_support_subset sub)
    _ = _ := by
      simp only [f,sub_mul,Fintype.sum_prod_type,Finset.sum_sub_distrib,Mechanism.xB,Mechanism.xS,
        tsum_fintype,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => s j * A.x (i,j) θ)]

open Classical in
theorem bm38_weight_interim {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (gB : B → ℝ → ℝ) (gS : S → ℝ → ℝ) (mb : ∀ i, Measurable (gB i)) (ms : ∀ j, Measurable (gS j))
    (ib : ∀ i, Integrable (gB i) (I.buyerLaw i)) (is : ∀ j, Integrable (gS j) (I.sellerLaw j)) :
    Integrable (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) (typeMeasure I) ∧
    (∫ θ : Profile B S, ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ ∂typeMeasure I) =
    (∑ i, ∫ t, gB i t * A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, gS j t * A.interimXS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have margB (i) : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
  have margS (j) : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
  have bound (e) (θ) : ‖A.x e θ‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A.x e θ from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hb (i) : Integrable (fun θ : Profile B S => gB i (θ.1 i)*A.xB i θ) (typeMeasure I) := by
    simp_rw [Mechanism.xB,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro j _
    apply (((margB i).integrable_comp (mb i).aestronglyMeasurable).mpr (ib i)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have hs (j) : Integrable (fun θ : Profile B S => gS j (θ.2 j)*A.xS j θ) (typeMeasure I) := by
    simp_rw [Mechanism.xS,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro i _
    apply (((margS j).integrable_comp (ms j).aestronglyMeasurable).mpr (is j)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have eq : (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) =
      fun θ => (∑ i, gB i (θ.1 i)*A.xB i θ) - ∑ j, gS j (θ.2 j)*A.xS j θ :=
    funext fun θ => bm38_weight_split hI A θ (fun i => gB i (θ.1 i)) (fun j => gS j (θ.2 j))
  rw [eq]
  have h1 := integrable_finsetSum Finset.univ (fun i _ => hb i)
  have h2 := integrable_finsetSum Finset.univ (fun j _ => hs j)
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,integral_finsetSum _ (fun i _ => hb i),integral_finsetSum _ (fun j _ => hs j)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply bm38_weighted_interim_one _ (fun p => updateBuyer p.2 i p.1) (margB i) _ (bm_resampleB I hI i)
      _ _ (mb i) _ (bm_meas_xB A i) (hb i)
    · unfold updateBuyer; fun_prop
    · intro t θ; simp [updateBuyer]
  · apply Finset.sum_congr rfl
    intro j _
    apply bm38_weighted_interim_one _ (fun p => updateSeller p.2 j p.1) (margS j) _ (bm_resampleS I hI j)
      _ _ (ms j) _ (bm_meas_xS A j) (hs j)
    · unfold updateSeller; fun_prop
    · intro t θ; simp [updateSeller]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_rev_marginal {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (ha : A.Admissible) :
    A.Rev = (∑ i, ∫ t, A.interimPayB i t ∂I.buyerLaw i) + ∑ j, ∫ t, A.interimPayS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  rw [bm6_rev_interim I hI A ha]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have upd : Measurable (fun p : ℝ × Profile B S => updateBuyer p.2 i p.1) := by unfold updateBuyer; fun_prop
    have mf : StronglyMeasurable (A.interimPayB i) :=
      ((A.pay_meas (.inl i)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
  · apply Finset.sum_congr rfl
    intro j _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have upd : Measurable (fun p : ℝ × Profile B S => updateSeller p.2 j p.1) := by unfold updateSeller; fun_prop
    have mf : StronglyMeasurable (A.interimPayS j) :=
      ((A.pay_meas (.inr j)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm38_int_pay (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) :
    (∀ i, Integrable (A.interimPayB i) (I.buyerLaw i)) ∧ ∀ j, Integrable (A.interimPayS j) (I.sellerLaw j) := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hi (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure I) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono ?_) ha.1⟩
    intro θ; change ‖A.pay θ u‖ₑ ≤ ∑' z, ENNReal.ofReal |A.pay θ z|
    simp_rw [← Real.enorm_eq_ofReal_abs]; exact ENNReal.le_tsum u
  constructor
  · intro i
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have hp := bm38_resample_marginal _ (fun p => updateBuyer p.2 i p.1) ev
      (by unfold updateBuyer; fun_prop) (bm_resampleB I hI i)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inl i))).integral_prod_left
  · intro j
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have hp := bm38_resample_marginal _ (fun p => updateSeller p.2 j p.1) ev
      (by unfold updateSeller; fun_prop) (bm_resampleS I hI j)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inr j))).integral_prod_left

theorem bm38_lag_account (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) (α : ℝ)
    (ib : ∀ i, Integrable (fun t : ℝ => t) (I.buyerLaw i)) (is : ∀ j, Integrable (fun t : ℝ => t) (I.sellerLaw j)) :
    A.GFT + α*A.Rev = (∑ i, ∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) +
      ∑ j, ∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j := by
  classical
  obtain ⟨pb,ps⟩ := bm38_int_pay hI A ha
  have hb (i) : Integrable (fun t => t*A.interimXB i t) (I.buyerLaw i) :=
    (ib i).mul_bdd (bm38_interimB_meas A hI i).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimB_abs A hI i t)
  have hs (j) : Integrable (fun t => t*A.interimXS j t) (I.sellerLaw j) :=
    (is j).mul_bdd (bm38_interimS_meas A hI j).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimS_abs A hI j t)
  have g := (bm38_weight_interim I hI A (fun _ t => t) (fun _ t => t) (fun _ => measurable_id) (fun _ => measurable_id) ib is).2
  have g' : A.GFT = (∑ i, ∫ t, t*A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, t*A.interimXS j t ∂I.sellerLaw j := by simpa only [Mechanism.GFT,Mechanism.gftIntegrand,tsum_fintype] using g
  have bb i : (∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) =
      (∫ t, t*A.interimXB i t ∂I.buyerLaw i) + α*∫ t, A.interimPayB i t ∂I.buyerLaw i := by
    rw [integral_add (hb i) ((pb i).const_mul α), integral_const_mul]
  have ss j : (∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j) =
      -(∫ t, t*A.interimXS j t ∂I.sellerLaw j) + α*∫ t, A.interimPayS j t ∂I.sellerLaw j := by
    rw [integral_add (f := fun t => -(t*A.interimXS j t)) (g := fun t => α*A.interimPayS j t) (hs j).neg ((ps j).const_mul α),
      integral_neg, integral_const_mul]
  rw [g',bm38_rev_marginal I hI A ha]
  simp only [bb,ss,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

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
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem bm38_finite_charge {D : Set ℝ} (hD : D.Finite) (p : ℝ → ℝ) :
    Measurable (D.indicator p) ∧ ∃ K : ℝ, ∀ t, |D.indicator p t| ≤ K := by
  classical
  constructor
  · apply measurable_of_measurable_on_compl_finite D hD
    have h : Dᶜ.domRestrict (D.indicator p) = fun _ => 0 := by
      funext x; exact indicator_of_notMem x.property _
    rw [h];exact measurable_const
  · obtain ⟨C,hC⟩ := (hD.image fun t => |p t|).bddAbove
    refine ⟨max C 0,fun t => ?_⟩
    by_cases h : t ∈ D
    · rw [indicator_of_mem h]; exact (hC ⟨t,h,rfl⟩).trans (le_max_left _ _)
    · simp [indicator_of_notMem h,le_max_right]

private theorem bm38_interval_charge {l u : ℝ} (p φ : ℝ → ℝ) (hm : Measurable p) (hc : Continuous φ)
    (C : ℝ) (hp : ∀ t, |p t| ≤ |t| * C) :
    Measurable ((Icc l u).indicator (fun t => p t - φ t)) ∧
      ∃ K : ℝ, ∀ t, |(Icc l u).indicator (fun t => p t - φ t) t| ≤ K := by
  refine ⟨(hm.sub hc.measurable).indicator measurableSet_Icc,?_⟩
  have hb := (isCompact_Icc (a:=l) (b:=u)).bddAbove_image (f:= fun t => |t| * C + |φ t|)
    ((continuous_abs.mul continuous_const).add hc.abs).continuousOn
  obtain ⟨K,hK⟩ := hb
  refine ⟨max K 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc l u
  · rw [indicator_of_mem ht]
    exact (abs_sub _ _).trans ((add_le_add (hp t) (le_refl |φ t|)).trans ((hK ⟨t,ht,rfl⟩).trans (le_max_left _ _)))
  · simp [indicator_of_notMem ht,le_max_right]

theorem bm38_pay_functions {μ : Measure ℝ} {D : Set ℝ} (hD : IsAuxDomain μ D)
    (q : ℝ → ℝ) (hm : Measurable q) (C : ℝ) (hc : ∀ t, |q t| ≤ C) :
    (Measurable (D.indicator (buyerEnvelopePay D q)) ∧ ∃ K : ℝ, ∀ t, |D.indicator (buyerEnvelopePay D q) t| ≤ K) ∧
    (Measurable (D.indicator (sellerEnvelopePay D q)) ∧ ∃ K : ℝ, ∀ t, |D.indicator (sellerEnvelopePay D q) t| ≤ K) := by
  by_cases hf : D.Finite
  · exact ⟨bm38_finite_charge hf _,bm38_finite_charge hf _⟩
  obtain ⟨l,u,hl,rfl⟩ := hD.1.resolve_left (fun h => hf h.1)
  have hq : ∀ a b, IntervalIntegrable q volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun t => hc t)
  have hb := intervalIntegral.continuous_primitive hq l
  have hs : Continuous (fun t => ∫ x in t..u, q x) := by
    apply (intervalIntegral.continuous_primitive hq u).neg.congr
    intro t; exact (intervalIntegral.integral_symm u t).symm
  have eb : buyerEnvelopePay (Icc l u) q = fun t => t*q t - ∫ x in l..t, q x := by
    funext t;simp [buyerEnvelopePay,buyerRent,hf,csInf_Icc hl]
  have es : sellerEnvelopePay (Icc l u) q = fun t => -(t*q t) - ∫ x in t..u, q x := by
    funext t;simp [sellerEnvelopePay,sellerRent,hf,csSup_Icc hl]
  rw [eb,es]
  exact ⟨bm38_interval_charge (fun t => t*q t) _ (measurable_id.mul hm) hb C
      (fun t => (abs_mul t _).le.trans (mul_le_mul_of_nonneg_left (hc t) (abs_nonneg t))),
    bm38_interval_charge (fun t => -(t*q t)) _ (measurable_id.mul hm).neg hs C
      (fun t => by rw [abs_neg,abs_mul];gcongr; exact hc t)⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

/-- On each auxiliary domain, normalized envelope transfers and monotone interim allocations
implement truthfulness and nonnegative truthful utility. -/
theorem bm38_normalized_ic_ir (hJ : J.IsValid) 
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, IsAuxDomain (J.law z) (D z))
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
    · obtain ⟨l,u,hlu,he⟩ := (hD (.inl i)).1.resolve_left (fun h => hf h.1)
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
    · obtain ⟨l,u,hlu,he⟩ := (hD (.inr j)).1.resolve_left (fun h => hf h.1)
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

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm38_normalize (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hd : ∀ u, IsNaturalDomain (J.law u) (D u)) (A : Mechanism J)
    (hmB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) :
    ∃ R : Mechanism J, R.alloc = A.alloc ∧ R.Admissible ∧ R.IsBICOn D ∧ R.IsIIROn D ∧
      R.IsNormalizedEnvelope D ∧ ∃ K : ℝ, ∀ θ ∈ domainProfiles D, ∀ u, |R.pay θ u| ≤ K := by
  classical
  let : IsProbabilityMeasure (typeMeasure J) := bm38_prob_type hJ
  have hd' u := bm38_natural_aux (hd u)
  have hdom := bmDomain_ae J hJ D (fun u => mem_ae_iff.mpr (hd' u).2)
  let p : B ⊕ S → ℝ → ℝ := Sum.elim
    (fun i => (D (.inl i)).indicator (buyerEnvelopePay (D (.inl i)) (A.interimXB i)))
    (fun j => (D (.inr j)).indicator (sellerEnvelopePay (D (.inr j)) (A.interimXS j)))
  have hp (u) : Measurable (p u) ∧ ∃ k : ℝ, ∀ t, |p u t| ≤ k := by
    cases u with
    | inl i => exact (bm38_pay_functions (hd' _) _ (bm38_interimB_meas A hJ i) _ (bm38_interimB_abs A hJ i)).1
    | inr j => exact (bm38_pay_functions (hd' _) _ (bm38_interimS_meas A hJ j) _ (bm38_interimS_abs A hJ j)).2
  let R : Mechanism J := { A with
    pay := fun θ u => p u (Sum.elim θ.1 θ.2 u)
    pay_meas := fun u => by cases u with
                            | inl i => exact (hp (.inl i)).1.comp ((measurable_pi_apply i).comp measurable_fst)
                            | inr j => exact (hp (.inr j)).1.comp ((measurable_pi_apply j).comp measurable_snd) }
  have henv : R.IsNormalizedEnvelope D := by
    intro θ hθ
    exact ⟨fun i => indicator_of_mem (hθ.1 i) _,fun j => indicator_of_mem (hθ.2 j) _⟩
  have hIC := bm38_normalized_ic_ir hJ D hd' hdom R henv hmB hmS
  choose K hK using fun u => (hp u).2
  have hpay (θ : Profile B S) (u) : |R.pay θ u| ≤ K u := hK _ _
  have hK0 u : 0 ≤ K u := (abs_nonneg _).trans (hK u 0)
  refine ⟨R,rfl,?_,hIC.1,hIC.2,henv,∑ u, K u,fun θ _ u => (hpay θ u).trans
    (Finset.single_le_sum (fun d _ => hK0 d) (Finset.mem_univ u))⟩
  refine ⟨?_,?_,?_,?_⟩
  · apply lt_of_le_of_lt (b := ∫⁻ _θ : Profile B S, ∑' u, ENNReal.ofReal (K u) ∂typeMeasure J)
    · exact lintegral_mono fun θ => ENNReal.tsum_le_tsum fun u => ENNReal.ofReal_le_ofReal (hpay θ u)
    · simp [tsum_fintype,ENNReal.sum_lt_top]
  · choose k hk using fun u => bm38_bounded (hd' u)
    have h := bm_joint_ae J hJ (fun i t => t ∈ Set.Icc (-k (.inl i)) (k (.inl i)))
      (fun j t => t ∈ Set.Icc (-k (.inr j)) (k (.inr j)))
      (fun i => mem_ae_iff.mpr (hk (.inl i))) (fun j => mem_ae_iff.mpr (hk (.inr j)))
    let b (e : J.edges) := ENNReal.ofReal (k (.inl e.val.1) + k (.inr e.val.2))
    apply lt_of_le_of_lt (b := ∫⁻ _θ : Profile B S, ∑' e, b e ∂typeMeasure J)
    · apply lintegral_mono_ae
      filter_upwards [h] with θ ⟨hb,hs⟩
      apply ENNReal.tsum_le_tsum
      intro e
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul]
      calc
        _ ≤ |θ.1 e.val.1 - θ.2 e.val.2| * 1 := mul_le_mul_of_nonneg_left (bm38_x_abs R e.val θ) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one];exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hb _)) (abs_le.mpr (hs _)))
    · simp [b,tsum_fintype,ENNReal.sum_lt_top]
  · intro i r
    simpa [R,updateBuyer] using (integrable_const (μ:=typeMeasure J) (p (.inl i) r))
  · intro j r
    simpa [R,updateSeller] using (integrable_const (μ:=typeMeasure J) (p (.inr j) r))
end BilatMatch
end

section
open MeasureTheory Set
open scoped NNReal
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm38_certified_value (I : Market B S) (hI : I.IsValid) {α H : ℝ}
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, IsNaturalDomain (I.law u) (D u))
    (R : BM38Rule I) (hB : ∀ i, BM38Buyer α (I.buyerLaw i) (D (.inl i)) (R.buy i))
    (hS : ∀ j, BM38Seller α H (I.sellerLaw j) (D (.inr j)) (R.sell j))
    (hhi : ∀ i t, t ∈ D (.inl i) → R.buy i t < H) :
    ValphaOn I D α = ((∫ θ, matchingGFT (R.matched θ) (R.score θ) ∂typeMeasure I : ℝ) : EReal) := by
  classical
  have hmB (i : B) : MonotoneOn (R.mech.interimXB i) (D (.inl i)) :=
    fun t ht r hr h => R.qB i ((hB i).mono ht hr h)
  have hmS (j : S) : AntitoneOn (R.mech.interimXS j) (D (.inr j)) :=
    fun t ht r hr h => R.qS j ((hS j).mono ht hr h)
  obtain ⟨N,halloc,had,hic,hir,henv,hK⟩ := bm38_normalize I hI D hD R.mech hmB hmS
  have hdom := bm38_natural_all I hI D hD
  have hda (u) : ∀ᵐ t ∂I.law u, t ∈ D u := mem_ae_iff.mpr (bm38_natural_aux (hD u)).2
  have hiB (i : B) := bm38_natural_int (hD (.inl i))
  have hiS (j : S) := bm38_natural_int (hD (.inr j))
  have lag (M : Mechanism I) (hadM : M.Admissible) := bm38_lag_account hI M hadM α hiB hiS
  let weight (M : Mechanism I) (θ : Profile B S) :=
    ∑ e : I.edges, (R.buy e.1.1 (θ.1 e.1.1)-R.sell e.1.2 (θ.2 e.1.2))*M.x e θ
  let buySum (M : Mechanism I) := ∑ i, ∫ t, R.buy i t * M.interimXB i t ∂I.buyerLaw i
  let sellSum (M : Mechanism I) := ∑ j, ∫ t, R.sell j t * M.interimXS j t ∂I.sellerLaw j
  have hweight (M : Mechanism I) : Integrable (weight M) (typeMeasure I) ∧
      (∫ θ, weight M θ ∂typeMeasure I) = buySum M - sellSum M :=
    bm38_weight_interim I hI M R.buy R.sell R.mb R.ms (fun i => (hB i).int) (fun j => (hS j).int)
  have hx (e : B × S) (θ : Profile B S) : N.x e θ = R.mech.x e θ := by
    simp only [Mechanism.x,halloc]
  have hxB i : N.interimXB i = R.mech.interimXB i := by
    funext t; simp only [Mechanism.interimXB,Mechanism.xB,hx]
  have hxS j : N.interimXS j = R.mech.interimXS j := by
    funext t; simp only [Mechanism.interimXS,Mechanism.xS,hx]
  have hmax (A : Mechanism I) : (∫ θ, weight A θ ∂typeMeasure I) ≤ ∫ θ, weight N θ ∂typeMeasure I := by
    apply integral_mono (hweight A).1 (hweight N).1
    intro θ
    simp only [weight,hx]
    exact R.payoff_max A θ
  have hub (A : Mechanism I) (ad : A.Admissible) (ic : A.IsBICOn D) (ir : A.IsIIROn D) : A.GFT + α*A.Rev ≤ buySum A - sellSum A := by
    rw [lag A ad,sub_eq_add_neg]
    dsimp only [buySum,sellSum]
    rw [←Finset.sum_neg_distrib]
    apply add_le_add <;> apply Finset.sum_le_sum
    · intro i _
      exact (hB i).comp (A.interimXB i) (A.interimPayB i) (bm_ic_monoB A D ic i) (ic.1 i) (ir.1 i)
    · intro j _
      exact (hS j).comp (A.interimXS j) (A.interimPayS j) (Fintype.card B)
        (bm38_interimS_meas A hI j) (bm38_interimS_abs A hI j) (bm_interimXS_nonneg A j)
        (bm_ic_antiS A D ic j) (ic.2 j) (ir.2 j)
  have heq : N.GFT + α*N.Rev = buySum N - sellSum N := by
    rw [lag N had,sub_eq_add_neg]
    dsimp only [buySum,sellSum]
    rw [←Finset.sum_neg_distrib]
    congr 1 <;> apply Finset.sum_congr rfl
    · intro i _
      calc
        _ = ∫ t, t*N.interimXB i t + α*buyerEnvelopePay (D (.inl i)) (N.interimXB i) t ∂I.buyerLaw i := by
          apply integral_congr_ae
          filter_upwards [hda (.inl i)] with t ht
          rw [bm_intpayB hI D hdom N henv i t ht]
        _ = _ := (hB i).eqAt _ (hxB i ▸ R.qB_flat _ i)
    · intro j _
      calc
        _ = ∫ t, -(t*N.interimXS j t) + α*sellerEnvelopePay (D (.inr j)) (N.interimXS j) t ∂I.sellerLaw j := by
          apply integral_congr_ae
          filter_upwards [hda (.inr j)] with t ht
          rw [bm_intpayS hI D hdom N henv j t ht]
        _ = _ := (hS j).eqAt _ (Fintype.card B) (bm38_interimS_meas N hI j) (bm38_interimS_abs N hI j)
          (bm_ic_antiS N D hic j) (hxS j ▸ R.qS_flat _ j)
          (fun t ht he => by rw [hxS]; exact R.qS_quit hdom hhi j t he)
  have hobj : ((N.GFT + α*N.Rev : ℝ) : EReal) = ValphaOn I D α := by
    unfold ValphaOn
    apply le_antisymm
    · exact le_iSup₂_of_le N ⟨had,hic,hir⟩ le_rfl
    apply iSup_le; intro A
    apply iSup_le; rintro ⟨ad,ic,ir⟩
    apply EReal.coe_le_coe_iff.mpr
    have hwin := hmax A
    rw [(hweight A).2,(hweight N).2] at hwin
    exact ((hub A ad ic ir).trans hwin).trans_eq heq.symm
  rw [← hobj]
  apply congrArg (fun r : ℝ => (r : EReal))
  rw [heq,← (hweight N).2]
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  simp_rw [weight,hx,R.edge,mul_ite,mul_one,mul_zero]
  exact R.incidence_sum θ (R.mech.alloc_mem θ 0)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

open Classical in
noncomputable def bm38MaxWeight (F : Set (Set (B×S))) : Profile B S → ℝ :=
  if h : F.toFinset.Nonempty then F.toFinset.sup' h matchingGFT else 0

theorem bm38MaxWeight_meas (F : Set (Set (B×S))) : Measurable (bm38MaxWeight F) := by
  classical
  unfold bm38MaxWeight
  split
  · apply Finset.measurable_sup'
    intro M _
    unfold matchingGFT
    simp only [finsum_mem_eq_toFinset_sum]
    exact Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a.1).comp measurable_fst).sub
      ((measurable_pi_apply a.2).comp measurable_snd)
  · exact measurable_const

theorem bm38MaxWeight_spec (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ) (θ : Profile B S) :
    bm38MaxWeight I.family θ = matchingGFT (firstBestMatching I rank θ) θ := by
  classical
  have hn : I.family.toFinset.Nonempty := by simpa using hI.family_nonempty
  rw [bm38MaxWeight,dif_pos hn,Finset.sup'_apply]
  have hh := bm38_canonical_spec I hI rank (fun M => matchingGFT M θ)
  exact le_antisymm (Finset.sup'_le _ _ (fun M hM => hh.2.1 M (Set.mem_toFinset.mp hM)))
    (Finset.le_sup' (fun M => matchingGFT M θ) (Set.mem_toFinset.mpr hh.1))

theorem bm38_value_weights (I : Market B S) (hI : I.IsValid) {α H : ℝ}
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, IsNaturalDomain (I.law u) (D u))
    (b : B → ℝ → ℝ) (s : S → ℝ → ℝ)
    (hB : ∀ i, BM38Buyer α (I.buyerLaw i) (D (.inl i)) (b i))
    (hS : ∀ j, BM38Seller α H (I.sellerLaw j) (D (.inr j)) (s j))
    (hhi : ∀ i t, t ∈ D (.inl i) → b i t < H) :
    ValphaOn I D α =
      ((∫ θ : Profile B S, bm38MaxWeight I.family (bmMapProfile b s θ) ∂typeMeasure I : ℝ) : EReal) := by
  classical
  let rank (M : Set (B×S)) : ℕ := (Fintype.equivFin _ M).val
  have hi : IsTieOrder I rank := (Fin.val_injective.comp (Fintype.equivFin _).injective).injOn
  let R : BM38Rule I := ⟨hI,rank,hi,b,s,fun i => (hB i).meas, fun j => (hS j).meas⟩
  rw [bm38_certified_value I hI D hD R hB hS hhi]
  apply congrArg (fun r : ℝ => (r : EReal))
  apply integral_congr_ae
  exact ae_of_all _ fun θ => (bm38MaxWeight_spec I hI rank (bmMapProfile b s θ)).symm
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
open MeasureTheory Set
namespace BilatMatch
private theorem finite_best (a : ℝ) (U : ℝ → ℝ → ℝ) (hm : ∀ r, Measurable (U · r)) (D : Finset ℝ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Measurable (fun t => U t (f t)) ∧
      ∀ t, f t ∈ insert a D ∧ ∀ r ∈ insert a D, U t r ≤ U t (f t) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => a,measurable_const, hm a, fun t => by simp⟩
  | @insert b s _ ih =>
    obtain ⟨f,hf,hv,hw⟩ := ih
    let E := {t : ℝ | U t (f t) ≤ U t b}
    have hE : MeasurableSet E := measurableSet_le hv (hm b)
    let g := E.piecewise (fun _ => b) f
    refine ⟨g, Measurable.piecewise hE measurable_const hf, ?_, ?_⟩
    · have eq : (fun t => U t (g t)) = E.piecewise (U · b) (fun t => U t (f t)) := by
        funext t; by_cases h : t ∈ E <;> simp [g,Set.piecewise,h]
      rw [eq]; exact Measurable.piecewise hE (hm b) hv
    · intro t
      obtain ⟨hft,hmax⟩ := hw t
      have hsub : insert a s ⊆ insert a (insert b s) :=
        Finset.insert_subset_insert _ (Finset.subset_insert _ _)
      by_cases h : t ∈ E
      · rw [show g t = b by simp [g,Set.piecewise,h]]
        refine ⟨by simp, ?_⟩
        intro r hr
        by_cases hb : r = b
        · simp [hb]
        · exact (hmax r (by simpa [hb] using hr)).trans h
      · rw [show g t = f t by simp [g,Set.piecewise,h]]
        refine ⟨hsub hft, ?_⟩
        intro r hr
        by_cases hb : r = b
        · subst r; exact (le_of_not_ge h)
        · exact hmax r (by simpa [hb] using hr)

theorem finite_menu_extension (μ : Measure ℝ) (D : Set ℝ) (hd : D.Finite) (hne : D.Nonempty)
    (hs : ∀ᵐ t ∂μ, t ∈ D) (U : ℝ → ℝ → ℝ) (hm : ∀ r, Measurable (U · r))
    (hic : ∀ t ∈ D, ∀ r ∈ D, U t r ≤ U t t) (hir : ∀ t ∈ D, 0 ≤ U t t) :
    Nonempty (ReportRule μ id U) := by
  classical
  obtain ⟨a,ha⟩ := hne
  obtain ⟨f,hf,hv,hw⟩ := finite_best a U hm hd.toFinset
  have hw' (t) : f t ∈ D ∧ ∀ r ∈ D, U t r ≤ U t (f t) := by
    simpa only [Finset.insert_eq_of_mem (hd.mem_toFinset.mpr ha), hd.mem_toFinset] using hw t
  let g := D.piecewise id f
  have hg : Measurable g := Measurable.piecewise hd.measurableSet measurable_id hf
  have eq (t) : U t (g t) = U t (f t) := by
    by_cases h : t ∈ D
    · simp only [g,Set.piecewise,h,if_true,id_eq]
      exact le_antisymm ((hw' t).2 _ h) (hic t h _ (hw' t).1)
    · simp [g,Set.piecewise,h]
  let P := {t : ℝ | 0 ≤ U t (f t)}
  apply Nonempty.intro (makeRule g P D hg (measurableSet_le measurable_const hv) ?_ ?_ ?_ ?_)
  · exact hs.mono fun t ht => (hir t ht).trans ((hw' t).2 _ ht)
  · exact hs.mono fun t ht => by simp [g,Set.piecewise,ht]
  · intro t _
    by_cases ht : t ∈ D <;> simp [g,Set.piecewise,ht,(hw' t).1]
  · intro t
    rw [eq]
    exact ⟨fun h => ⟨h,(hw' t).2⟩,fun h r hr => ((hw' t).2 r hr).trans (le_of_not_ge h)⟩

theorem interval_menu_extension (μ : Measure ℝ) (l u : ℝ) (hlu : l ≤ u)
    (hs : ∀ᵐ t ∂μ, t ∈ Icc l u) (q p : ℝ → ℝ)
    (hm : MonotoneOn q (Icc l u))
    (hic : ∀ t ∈ Icc l u, ∀ r ∈ Icc l u, t*q r-p r ≤ t*q t-p t)
    (hir : ∀ t ∈ Icc l u, 0 ≤ t*q t-p t) :
    Nonempty (ReportRule μ id (fun t r => t*q r-p r)) := by
  classical
  let D := Icc l u
  let f := proj l u
  have mf : Measurable f := by unfold f proj; fun_prop
  have hmem (t) : f t ∈ D := ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩
  have hfix (t) (ht : t ∈ D) : f t = t := by simp [f,proj,min_eq_right ht.2,max_eq_right ht.1]
  have hmax (t) (r) (hr : r ∈ D) : t*q r-p r ≤ t*q (f t)-p (f t) := by
    by_cases hlo : t < l
    · rw [show f t = l by simp [f,proj,min_eq_right (hlo.le.trans hlu),max_eq_left hlo.le]]
      have a := hic l (left_mem_Icc.mpr hlu) r hr
      have b := mul_nonneg (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr (hm (left_mem_Icc.mpr hlu) hr hr.1))
      nlinarith only [a,b]
    by_cases hhi : u < t
    · rw [show f t = u by simp [f,proj,min_eq_left hhi.le,max_eq_right hlu]]
      have a := hic u (right_mem_Icc.mpr hlu) r hr
      have b := mul_nonneg (sub_nonneg.mpr hhi.le) (sub_nonneg.mpr (hm hr (right_mem_Icc.mpr hlu) hr.2))
      nlinarith only [a,b]
    have ht : t ∈ D := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
    rw [hfix t ht]
    exact hic t ht r hr
  let P := D ∪ (Iio l ∩ {t : ℝ | 0 ≤ t*q l-p l}) ∪ (Ioi u ∩ {t : ℝ | 0 ≤ t*q u-p u})
  have mP : MeasurableSet P := by
    apply MeasurableSet.union
    · exact measurableSet_Icc.union (measurableSet_Iio.inter (measurableSet_le measurable_const (by fun_prop)))
    · exact measurableSet_Ioi.inter (measurableSet_le measurable_const (by fun_prop))
  have hP (t : ℝ) : t ∈ P ↔ 0 ≤ t*q (f t)-p (f t) := by
    by_cases hlo : t < l
    · have ff : f t = l := by simp [f,proj,min_eq_right (hlo.le.trans hlu),max_eq_left hlo.le]
      simp [P,D,Set.mem_Icc,ff, hlo, not_le.mpr hlo,not_lt.mpr (hlo.le.trans hlu)]
    by_cases hhi : u < t
    · have ff : f t = u := by simp [f,proj,min_eq_left hhi.le,max_eq_right hlu]
      simp [P,D,Set.mem_Icc,ff, hhi,hlo,not_le.mpr hhi]
    have ht : t ∈ D := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
    exact ⟨fun _ => by rw [hfix t ht]; exact hir t ht,fun _ => Or.inl (Or.inl ht)⟩
  apply Nonempty.intro (makeRule f P D mf mP ?_ ?_ (fun t _ => hmem t) ?_)
  · exact hs.mono fun t ht => Or.inl (Or.inl ht)
  · exact hs.mono fun t ht => hfix t ht
  · exact fun t => ⟨fun h => ⟨(hP t).mp h,hmax t⟩,fun h r hr => (hmax t r hr).trans (le_of_not_ge (mt (hP t).mpr h))⟩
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
open MeasureTheory Set
namespace BilatMatch
private theorem auxRule (μ : Measure ℝ) (D : Set ℝ) (hd : IsAuxDomain μ D)
    (q p : ℝ → ℝ) (hm : MonotoneOn q D)
    (hic : ∀ t ∈ D, ∀ r ∈ D, t*q r-p r ≤ t*q t-p t)
    (hir : ∀ t ∈ D, 0 ≤ t*q t-p t) :
    Nonempty (ReportRule μ id (fun t r => t*q r-p r)) := by
  have hs : ∀ᵐ t ∂μ, t ∈ D := mem_ae_iff.mpr hd.2
  rcases hd.1 with ⟨hfin,hne⟩|⟨l,u,hlu,rfl⟩
  · exact finite_menu_extension μ D hfin hne hs _ (fun r => by fun_prop) hic hir
  · exact interval_menu_extension μ l u hlu hs q p hm hic hir

theorem bm_aux_extend {B S : Type*} [Fintype B] [Fintype S] (I : Market B S)
    (hI : I.IsValid) (D : B ⊕ S → Set ℝ) (hd : ∀ z, IsAuxDomain (I.law z) (D z))
    (A : Mechanism I) (ha : A.Admissible) (hc : A.IsBICOn D) (hr : A.IsIIROn D) :
    ∃ N : Mechanism I, N.Admissible ∧ N.IsBICOn (fun _ => Set.univ) ∧ N.IsIIROn (fun _ => Set.univ) ∧ N.GFT = A.GFT ∧ N.Rev = A.Rev := by
  classical
  have hb (i : B) : Nonempty (ReportRule (I.buyerLaw i) id (A.utilB i)) :=
    auxRule _ _ (hd (.inl i)) _ _ (bm_ic_monoB A D hc i) (hc.1 i) (hr.1 i)
  have hs (j : S) : Nonempty (ReportRule (I.sellerLaw j) id (A.utilS j)) := by
    have hh := auxRule _ _ (hd (.inr j)) (fun r => -A.interimXS j r) (A.interimPayS j)
      (fun _ hx _ hy h => neg_le_neg (bm_ic_antiS A D hc j hx hy h))
      (by simpa only [mul_neg,Mechanism.utilS] using hc.2 j)
      (by simpa only [mul_neg,Mechanism.utilS] using hr.2 j)
    change Nonempty (ReportRule (I.law (.inr j)) id (fun t r => -(t*A.interimXS j r)-A.interimPayS j r))
    simpa only [mul_neg] using hh
  let BR i := (hb i).some
  let SR j := (hs j).some
  let T : ReportTranslation B S :=
    ⟨fun i => (BR i).map,fun j => (SR j).map, fun i => (BR i).map_meas,fun j => (SR j).map_meas,
     fun i => (BR i).active,fun j => (SR j).active,fun i => (BR i).active_meas,fun j => (SR j).active_meas⟩
  have hm : bmMapProfile T.f T.g =ᵐ[typeMeasure I] id := by
    have h := bm_joint_ae I hI (fun i t => T.f i t = t) (fun j t => T.g j t = t)
      (fun i => (BR i).ae_map) (fun j => (SR j).ae_map)
    exact h.mono fun θ ⟨b,s⟩ => Prod.ext (funext b) (funext s)
  have hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure I) :=
    ⟨T.profile_meas, (Measure.map_congr hm).trans Measure.map_id⟩
  have ht := T.active_ae hI (fun i => (BR i).ae_active) (fun j => (SR j).ae_active)
  let N := T.lift I I hI rfl A
  have outcomes : ∀ᵐ θ ∂typeMeasure I, (∀ e, N.x e θ = A.x e θ) ∧ ∀ z, N.pay θ z = A.pay θ z := by
    filter_upwards [ht,hm] with θ hθ hφ
    constructor
    · intro e; exact (T.x_eq hI rfl A θ e).trans ((if_pos hθ).trans (congrArg (A.x e) hφ))
    · intro z; exact (T.pay_eq hI rfl A θ z).trans ((if_pos hθ).trans (congrArg (fun x => A.pay x z) hφ))
  refine ⟨N,⟨?_,?_,T.integrableB hI rfl A hp ht ha,T.integrableS hI rfl A hp ht ha⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ha.1
    filter_upwards [outcomes] with θ h
    simp only [h.2]
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ha.2.1
    filter_upwards [outcomes] with θ h
    simp only [h.1]
  · intro i t _ r _
    simpa only [N,T.utilB_eq hI rfl A hp ht] using (BR i).ic t r
  · intro j t _ r _
    simpa only [N,T.utilS_eq hI rfl A hp ht] using (SR j).ic t r
  · intro i t _
    simpa only [N,T.utilB_eq hI rfl A hp ht] using (BR i).ir t
  · intro j t _
    simpa only [N,T.utilS_eq hI rfl A hp ht] using (SR j).ir t
  · apply integral_congr_ae
    filter_upwards [outcomes] with θ h
    simp only [Mechanism.gftIntegrand,h.1]
  · apply integral_congr_ae
    filter_upwards [outcomes] with θ h
    simp only [h.2]

theorem bm_aux_value {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (D : B ⊕ S → Set ℝ) (hd : ∀ z, IsAuxDomain (I.law z) (D z)) (α : ℝ) :
    ValphaOn I D α = Valpha I α := by
  apply le_antisymm
  · apply iSup_le; intro A; apply iSup_le; rintro ⟨ha,hc,hr⟩
    obtain ⟨N,ha',hc',hr',hg,hv⟩ := bm_aux_extend I hI D hd A ha hc hr
    apply le_iSup₂_of_le N ⟨ha',hc',hr'⟩
    rw [hg,hv]
  · apply iSup_le; intro A; apply iSup_le; rintro ⟨ha,⟨hb,hs⟩,⟨hi,hj⟩⟩
    exact le_iSup₂_of_le A ⟨ha,⟨fun i t _ r _ => hb i t trivial r trivial,
      fun j t _ r _ => hs j t trivial r trivial⟩,
      ⟨fun i t _ => hi i t trivial,fun j t _ => hj j t trivial⟩⟩ le_rfl

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm37_value (α : ℝ) (hα : 0 ≤ α) (I : Market B S) (hI : I.IsValid)
    (hb : ∀ i, IsFiniteSupport (I.buyerLaw i))
    (hs : ∀ j, IsFiniteSupport (I.sellerLaw j) ∨ IsRegularIntervalSeller α (I.sellerLaw j)) :
    Valpha I α = Valpha (regularizedMarket α I) α := by
  classical
  let K := regularizedMarket α I
  have he (j : S) : ∃ D, IsNaturalDomain (I.sellerLaw j) D := by
    rcases hs j with hf|⟨l,u,f,hr,_⟩
    · exact ⟨_,Or.inl ⟨hf,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨l,u,f,hr,rfl⟩⟩
  choose DS hds using he
  let DB := fun i => atoms (I.buyerLaw i)
  let D := Sum.elim DB DS
  have hd (z) : IsNaturalDomain (I.law z) (D z) := by
    cases z with
    | inl i => exact Or.inl ⟨hb i,rfl⟩
    | inr j => exact hds j
  have hbd (z) : BddAbove (D z) := by
    rcases hd z with ⟨hf,he⟩ | ⟨l,u,f,hr,he⟩
    · exact he ▸ (bm_finite_atoms hf).1.bddAbove
    · exact he ▸ bddAbove_Icc
  choose m hm using hbd
  let H := 1 + ∑ z : B⊕S, |(1+α)*m z|
  have hhigh z t (ht : t ∈ D z) : (1+α)*t < H := by
    have hle := mul_le_mul_of_nonneg_left (hm z ht) (by linarith : 0 ≤ 1+α)
    have hsum : |(1+α)*m z| ≤ ∑ v : B⊕S, |(1+α)*m v| :=
      Finset.single_le_sum (f:=fun v : B⊕S => |(1+α)*m v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
    dsimp [H]
    linarith [le_abs_self ((1+α)*m z)]
  choose b hB using fun i => bm38_make_buyer (hb i) hα
  choose VS s t g hvs hS hT hpres hlink using
    fun j => bm37_paired hα (hds j) (hs j) (hhigh (.inr j))
  let V := Sum.elim DB VS
  have hv (z) : IsNaturalDomain (K.law z) (V z) := by
    cases z with
    | inl i => exact Or.inl ⟨hb i,rfl⟩
    | inr j => exact hvs j
  have hK : K.IsValid := by
    refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,hI.buyerLaw_prob,?_⟩
    intro j
    rcases hvs j with ⟨hf,_⟩ | ⟨_,_,_,hr,_⟩
    · exact hf.1
    · exact hr.2.2.1
  have hmap : bmMapped I (fun _ => id) g = K := by
    unfold bmMapped K regularizedMarket; simp only [Measure.map_id]
    congr 1;funext j;exact (hpres j).map_eq
  have hp : MeasurePreserving (bmMapProfile (fun _ => id) g) (typeMeasure I) (typeMeasure K) :=
    hmap ▸ bm_map_preserving I hI (fun _ => id) g (fun _ => measurable_id) (fun j => (hpres j).measurable)
  have hbj (i) (x) (hx : x ∈ DB i) : b i x < H := ((hB i).bound x hx).trans_lt (hhigh (.inl i) x hx)
  rw [← bm_aux_value I hI D (fun z => bm38_natural_aux (hd z)),
    ← bm_aux_value K hK V (fun z => bm38_natural_aux (hv z))]
  rw [bm38_value_weights I hI D hd b s hB hS hbj,bm38_value_weights K hK V hv b t hB hT hbj]
  apply congrArg (fun r : ℝ => (r : EReal))
  have hm : Measurable (fun θ : Profile B S => bm38MaxWeight K.family (bmMapProfile b t θ)) :=
    (bm38MaxWeight_meas _).comp ((measurable_pi_lambda _ (fun i => (hB i).meas.comp
      ((measurable_pi_apply i).comp measurable_fst))).prodMk (measurable_pi_lambda _ (fun j =>
      (hT j).meas.comp ((measurable_pi_apply j).comp measurable_snd))))
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  have hh := bm_joint_ae I hI (fun _ _ => True) _ (fun _ => ae_of_all _ (fun _ => trivial)) hlink
  apply integral_congr_ae
  filter_upwards [hh] with θ ⟨_,hθ⟩
  exact congrArg (fun v => bm38MaxWeight I.family (fun i => b i (θ.1 i),v)) (funext (fun j => (hθ j).symm))
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

def bm37Hinge (f : ℝ → ℝ) : Prop :=
    (∃ a, ∀ x, f x = a) ∨ ∃ a b, ∀ x, f x = max a (b-x)

theorem bm37Hinge_sup {f g : ℝ → ℝ} (hf : bm37Hinge f) (hg : bm37Hinge g) : bm37Hinge (f ⊔ g) := by
  rcases hf with ⟨a,ha⟩ | ⟨a,b,ha⟩ <;> rcases hg with ⟨c,hc⟩ | ⟨c,d,hc⟩
  · exact Or.inl ⟨max a c,fun x => by simp [Pi.sup_apply,ha,hc]⟩
  · exact Or.inr ⟨max a c,d,fun x => by simp [Pi.sup_apply,ha,hc,max_assoc]⟩
  · exact Or.inr ⟨max a c,b,fun x => by simp [Pi.sup_apply,ha,hc,max_comm,max_left_comm,max_assoc]⟩
  · refine Or.inr ⟨max a c,max b d,fun x => ?_⟩
    simp [Pi.sup_apply,ha,hc,max_sub_sub_right,max_comm,max_left_comm,max_assoc]

variable {B S : Type*} [Fintype B] [Fintype S]
noncomputable def bm37MatchScore (M : Set (B × S)) (θ : Profile B S) : ℝ :=
    ∑' e : M, max (θ.1 e.val.1 - θ.2 e.val.2) 0

theorem bm37_match_hinge {E M : Set (B × S)} (hM : IsMatching E M) (θ : Profile B S) (j : S) :
    bm37Hinge (fun c => bm37MatchScore M (updateSeller θ j c)) := by
  classical
  let V (e : M) := max (θ.1 e.val.1 - θ.2 e.val.2) 0
  by_cases h : ∃ e : M, e.val.2 = j
  · obtain ⟨e,he⟩ := h
    let A := ∑ d ∈ Finset.univ.erase e, V d
    refine Or.inr ⟨A,A + θ.1 e.val.1,?_⟩
    intro c
    change bm37MatchScore M (updateSeller θ j c) = _
    unfold bm37MatchScore; rw [tsum_fintype,← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    have hh : ∀ d ∈ Finset.univ.erase e, d.val.2 ≠ j := by
      intro d hd hd'
      exact (Finset.mem_erase.mp hd).1 (Subtype.ext (hM.2 _ d.property _ e.property (Or.inr (hd'.trans he.symm))))
    have hs : (∑ d ∈ Finset.univ.erase e,
        max ((updateSeller θ j c).1 d.val.1 - (updateSeller θ j c).2 d.val.2) 0) = A := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [updateSeller,Function.update_of_ne (hh d hd),V]
    rw [hs]
    simp only [updateSeller,he,Function.update_self]
    rw [add_max,add_zero,max_comm]
    ring_nf
  · refine Or.inl ⟨∑' e, V e,fun c => ?_⟩
    change bm37MatchScore M (updateSeller θ j c) = _
    unfold bm37MatchScore
    apply tsum_congr; intro e
    simp [updateSeller,Function.update_of_ne (fun he => h ⟨e,he⟩),V]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm37_score_ofReal (M : Set (B × S)) (θ : Profile B S) :
    ENNReal.ofReal (bm37MatchScore M θ) =
      ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2) := by
  classical
  simp only [bm37MatchScore,tsum_fintype,ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
  simp

noncomputable def bm37Score (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

theorem bm37_welfare_hinge (I : Market B S) (hI : I.IsValid) (θ : Profile B S) (j : S) :
    ∃ W : ℝ → ℝ, bm37Hinge W ∧ (∀ c, 0 ≤ W c) ∧
      ∀ c, bm37Score I (updateSeller θ j c) = ENNReal.ofReal (W c) := by
  classical
  let T := (Set.toFinite I.family).toFinset
  have ht : T.Nonempty := (Set.toFinite I.family).toFinset_nonempty.mpr hI.family_nonempty
  let F (M : Set (B × S)) (c : ℝ) := bm37MatchScore M (updateSeller θ j c)
  let W := T.sup' ht F
  refine ⟨W,Finset.sup'_induction (p := bm37Hinge) ht F (fun _ hi _ hj => bm37Hinge_sup hi hj)
    (fun M hM => bm37_match_hinge (hI.family_matching M ((Set.toFinite I.family).mem_toFinset.mp hM)) θ j),?_,?_⟩
  · intro c
    obtain ⟨M,hM⟩ := ht
    exact le_trans (tsum_nonneg fun _ => le_max_right _ _) (Finset.le_sup' F hM c)
  · intro c
    apply le_antisymm
    · apply iSup₂_le; intro M hM; rw [← bm37_score_ofReal]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' F ((Set.toFinite I.family).mem_toFinset.mpr hM) c)
    · have he := Finset.apply_sup'_eq_sup'_comp (f := F) ht (fun (f : ℝ → ℝ) => f c) (fun _ _ => rfl)
      obtain ⟨M,hM,h⟩ := Finset.exists_mem_eq_sup' ht (fun M => F M c)
      change ENNReal.ofReal (W c) ≤ _
      rw [show W c = F M c from he.trans h]
      rw [show F M c = bm37MatchScore M (updateSeller θ j c) from rfl,bm37_score_ofReal]
      exact le_iSup₂_of_le M ((Set.toFinite I.family).mem_toFinset.mp hM) le_rfl

theorem bm37_hinge_integral {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) (hα : 0 ≤ α)
    (W : ℝ → ℝ) (hw : bm37Hinge W) (h0 : ∀ x, 0 ≤ W x) :
    (∫⁻ c, ENNReal.ofReal (W c) ∂F) ≤ ∫⁻ c, ENNReal.ofReal (W c) ∂(reconLaw α F) := by
  let hr := bm37_prob_finite hf α
  let : IsProbabilityMeasure F := hf.1
  let : IsProbabilityMeasure (reconLaw α F) := hr.1
  have hi {μ : Measure ℝ} (hμ : IsFiniteSupport μ) (f : ℝ → ℝ) : Integrable f μ := by
    let : IsProbabilityMeasure μ := hμ.1
    exact bm6_int_any (bm_finite_atoms hμ).1 (bm_finite_atoms hμ).2 f
  rw [← ofReal_integral_eq_lintegral_ofReal (hi hf _) (ae_of_all _ h0),
    ← ofReal_integral_eq_lintegral_ofReal (hi hr _) (ae_of_all _ h0)]
  apply ENNReal.ofReal_le_ofReal
  rcases hw with ⟨a,ha⟩ | ⟨a,b,h⟩
  · simp [ha]
  · have he : W = fun c => a + max ((b-a)-c) 0 := by
      funext c; rw [h,add_max,add_zero,max_comm a]; ring_nf
    rw [he,integral_add (integrable_const _) (hi hf _),integral_add (integrable_const _) (hi hr _)]
    simpa using add_le_add_left (bm37_closed_B3 α hα F hf (b-a)) a

theorem bm37_conditional_FB (I : Market B S) (hI : I.IsValid) (θ : Profile B S) (j : S)
    {F : Measure ℝ} (hf : IsFiniteSupport F) (α : ℝ) (hα : 0 ≤ α) :
    (∫⁻ c, bm37Score I (updateSeller θ j c) ∂F) ≤
      ∫⁻ c, bm37Score I (updateSeller θ j c) ∂(reconLaw α F) := by
  obtain ⟨W,hh,h0,he⟩ := bm37_welfare_hinge I hI θ j
  simp_rw [he]
  exact bm37_hinge_integral hf α hα W hh h0
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

private theorem bm37_shuffle {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν ρ : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (X × Y) × (X × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (μ.prod ρ)) ((μ.prod μ).prod (ν.prod ρ)) := by
  have stage := measurePreserving_prodAssoc μ ν (μ.prod ρ)
  have mid := ((measurePreserving_prodAssoc μ ν ρ).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ρ))).comp
      (measurePreserving_prodAssoc ν μ ρ).symm
  exact ((measurePreserving_prodAssoc μ μ (ν.prod ρ)).symm.comp
    ((MeasurePreserving.id μ).prod mid)).comp stage

open Classical in
private theorem bm37_select (ν ρ : S → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)] (j : S)
    (hs : ∀ d, d ≠ j → ν d = ρ d) :
    MeasurePreserving (fun p : (S → ℝ) × (S → ℝ) => Function.update p.1 j (p.2 j))
      ((Measure.infinitePi ν).prod (Measure.infinitePi ρ)) (Measure.infinitePi ρ) := by
  classical
  let sel (i : S) (p : ℝ × ℝ) := if i = j then p.2 else p.1
  have hh (i : S) : MeasurePreserving (sel i) ((ν i).prod (ρ i)) (ρ i) := by
    by_cases h : i = j
    · simpa [sel,h] using (measurePreserving_snd (μ := ν i) (ν := ρ i))
    · simpa [sel,h, hs i h] using (measurePreserving_fst (μ := ρ i) (ν := ρ i))
  have H := (measurePreserving_pi _ _ hh).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ S ν ρ).symm
  simp only [Measure.infinitePi_eq_pi]
  convert H using 1
  funext z i
  by_cases h : i = j
  · subst i; simp [sel];rfl
  · simp [sel,Function.update_of_ne h,h];rfl

noncomputable def bm37Swap (I : Market B S) (j : S) (F : Measure ℝ) : Market B S := by
  classical
  exact { I with sellerLaw := Function.update I.sellerLaw j F }

theorem bm37_swap_valid (I : Market B S) (hI : I.IsValid) (j : S) (F : Measure ℝ) [IsProbabilityMeasure F] :
    (bm37Swap I j F).IsValid := by
  classical
  refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,hI.buyerLaw_prob,?_⟩
  intro d
  by_cases h : d = j
  · subst d; simpa [bm37Swap] using (inferInstance : IsProbabilityMeasure F)
  · simpa [bm37Swap,h] using hI.sellerLaw_prob d

theorem bm37_swap_FB (I : Market B S) (hI : I.IsValid) (j : S) (F : Measure ℝ) [IsProbabilityMeasure F] :
    FB (bm37Swap I j F) = ∫⁻ θ, ∫⁻ c, bm37Score I (updateSeller θ j c) ∂F ∂typeMeasure I := by
  classical
  let K := bm37Swap I j F
  have hk := bm37_swap_valid I hI j F
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (I.sellerLaw i) := hI.sellerLaw_prob
  let : ∀ i, IsProbabilityMeasure (K.buyerLaw i) := hk.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (K.sellerLaw i) := hk.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure K) := by unfold typeMeasure; infer_instance
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have hscore : Measurable (bm37Score I) := by
    unfold bm37Score
    refine Measurable.iSup fun M => Measurable.iSup fun _ => Measurable.tsum fun e => ?_
    exact (((measurable_pi_apply e.val.1).comp measurable_fst).sub
      ((measurable_pi_apply e.val.2).comp measurable_snd)).ennreal_ofReal
  let select := fun p : Profile B S × Profile B S => updateSeller p.1 j (p.2.2 j)
  have hpres : MeasurePreserving select ((typeMeasure I).prod (typeMeasure K)) (typeMeasure K) := by
    exact ((measurePreserving_fst (μ := Measure.infinitePi I.buyerLaw) (ν := Measure.infinitePi I.buyerLaw)).prod
      (bm37_select I.sellerLaw K.sellerLaw j (fun d hd => by simp [K,bm37Swap,hd]))).comp
      (bm37_shuffle _ _ _)
  have hcoord : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure K) F := by
    have H := (measurePreserving_eval_infinitePi K.sellerLaw j).comp
      (measurePreserving_snd (μ := Measure.infinitePi I.buyerLaw) (ν := Measure.infinitePi K.sellerLaw))
    simpa [K,bm37Swap,typeMeasure,Function.comp_def,Function.eval] using H
  change (∫⁻ θ, bm37Score I θ ∂typeMeasure K) = _
  rw [← hpres.lintegral_comp hscore]
  rw [lintegral_prod (fun p => bm37Score I (select p)) (hscore.comp hpres.measurable).aemeasurable]
  apply lintegral_congr
  intro θ
  have hm : Measurable (fun c => updateSeller θ j c) := by
    unfold updateSeller; fun_prop
  exact hcoord.lintegral_comp (hscore.comp hm)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm37_one_FB (I : Market B S) (hI : I.IsValid) (j : S) (α : ℝ) (hα : 0 ≤ α) :
    FB I ≤ FB (bm37Swap I j (regularize α (I.sellerLaw j))) := by
  classical
  let F := I.sellerLaw j
  have hr : bm37Swap I j F = I := by simp [bm37Swap,F]
  by_cases hf : IsFiniteSupport F
  · let : IsProbabilityMeasure F := hf.1
    let : IsProbabilityMeasure (reconLaw α F) := (bm37_prob_finite hf α).1
    rw [show regularize α (I.sellerLaw j) = reconLaw α F from if_pos hf,bm37_swap_FB I hI j]
    calc
      FB I = ∫⁻ θ, ∫⁻ c, bm37Score I (updateSeller θ j c) ∂F ∂typeMeasure I := (congrArg FB hr).symm.trans (bm37_swap_FB I hI j F)
      _ ≤ _ := lintegral_mono (fun θ => bm37_conditional_FB I hI θ j hf α hα)
  · rw [show regularize α (I.sellerLaw j) = F from if_neg hf,hr]

open Classical in
private noncomputable def bm37Partial (I : Market B S) (α : ℝ) (U : Finset S) : Market B S :=
  { I with sellerLaw := fun j => if j ∈ U then regularize α (I.sellerLaw j) else I.sellerLaw j }

theorem bm37_FB (I : Market B S) (hI : I.IsValid) (α : ℝ) (hα : 0 ≤ α) :
    FB I ≤ FB (regularizedMarket α I) := by
  classical
  let P := bm37Partial I α
  have hv (U : Finset S) : (P U).IsValid := by
    refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,hI.buyerLaw_prob,?_⟩
    intro j
    change IsProbabilityMeasure (if j ∈ U then regularize α (I.sellerLaw j) else I.sellerLaw j)
    split_ifs
    · by_cases hf : IsFiniteSupport (I.sellerLaw j)
      · simpa [regularize,hf] using (bm37_prob_finite hf α).1
      · simpa [regularize,hf] using hI.sellerLaw_prob j
    · exact hI.sellerLaw_prob j
  have ih (U : Finset S) : FB I ≤ FB (P U) := by
    induction U using Finset.induction_on with
    | empty => simp [P,bm37Partial]
    | @insert j U hj ih =>
      have h := bm37_one_FB (P U) (hv U) j α hα
      have heq : P (insert j U) = bm37Swap (P U) j (regularize α ((P U).sellerLaw j)) := by
        simp only [P,bm37Partial,bm37Swap]
        congr 1
        funext i; by_cases he : i = j
        · subst i; simp [hj]
        · simp [he]
      rw [heq]
      exact ih.trans h
  simpa [P,bm37Partial,regularizedMarket] using ih Finset.univ
end BilatMatch
end

section
open MeasureTheory BilatMatch
theorem proven (α : ℝ) (hα : 0 ≤ α) {B S : Type*} [Fintype B] [Fintype S]
    (I : Market B S) (hI : I.IsValid) (hB : ∀ i, IsFiniteSupport (I.buyerLaw i))
    (hS : ∀ j, IsFiniteSupport (I.sellerLaw j) ∨ IsRegularIntervalSeller α (I.sellerLaw j)) :
    (∀ j, IsFiniteSupport (I.sellerLaw j) →
      IsAlphaWeaklyRegular α (reconLaw α (I.sellerLaw j)) (atoms (reconLaw α (I.sellerLaw j)))
        (alphaVirtualCost α (reconLaw α (I.sellerLaw j))) ∧
      ∀ k < nAtoms (I.sellerLaw j), reconLaw α (I.sellerLaw j) {reconCost α (I.sellerLaw j) k} =
        I.sellerLaw j {sortedAtom (I.sellerLaw j) k}) ∧
    Valpha I α = Valpha (regularizedMarket α I) α ∧
    FB I ≤ FB (regularizedMarket α I) := by
  refine ⟨fun j hf => ⟨bm37_recon_weak α hα hf,(bm37_closed_B2 α hα _ hf).2.1⟩,bm37_value α hα I hI hB hS,bm37_FB I hI α hα⟩
end
end Proof37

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
open MeasureTheory Set
namespace BilatMatch
def BM32Atomic {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop := ∃ D : Set X, D.Finite ∧ ∀ᵐ x ∂μ, x ∈ D

theorem bm32_atomic_int {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure X}
    [IsFiniteMeasure μ] (h : BM32Atomic μ) (f : X → ℝ) : Integrable f μ := by
  obtain ⟨D,hD,h'⟩ := h; exact bm6_int_any hD h' f

theorem bm32_atomic_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {μ : Measure X} {ν : Measure Y}
    [SFinite ν] (hx : BM32Atomic μ) (hy : BM32Atomic ν) : BM32Atomic (μ.prod ν) := by
  obtain ⟨D,hD,hd⟩ := hx; obtain ⟨E,hE,he⟩ := hy
  refine ⟨D ×ˢ E,hD.prod hE,(Measure.ae_prod_mem_iff_ae_ae_mem (hD.measurableSet.prod hE.measurableSet)).mpr ?_⟩
  exact hd.mono fun x hx => he.mono fun y hy => ⟨hx,hy⟩

theorem bm32_atomic_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hx : BM32Atomic μ) (hy : BM32Atomic ν) (f : X → Y → ℝ) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap (bm32_atomic_int (bm32_atomic_prod hx hy) (Function.uncurry f))

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm32_buyerRent_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : Set ℝ) (hd : D.Finite) (F : ℝ → X → ℝ) (hi : ∀ u ∈ D, Integrable (F u) μ) (v : ℝ) :
    buyerRent D (fun u => ∫ x, F u x ∂μ) v = ∫ x, buyerRent D (fun u => F u x) v ∂μ := by
  classical
  have hset : {d : ℝ | d ∈ D ∧ d < v}.Finite := hd.subset fun _ h => h.1
  simp only [buyerRent,if_pos hd,finsum_mem_eq_finite_toFinset_sum _ hset]
  rw [integral_finsetSum _ fun u hu => (hi u (hset.mem_toFinset.mp hu).1).const_mul _]
  simp_rw [integral_const_mul]

theorem bm32_sellerRent_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : Set ℝ) (hd : D.Finite) (F : ℝ → X → ℝ) (hi : ∀ u ∈ D, Integrable (F u) μ) (c : ℝ) :
    sellerRent D (fun u => ∫ x, F u x ∂μ) c = ∫ x, sellerRent D (fun u => F u x) c ∂μ := by
  classical
  have hset : {d : ℝ | d ∈ D ∧ c < d}.Finite := hd.subset fun _ h => h.1
  simp only [sellerRent,if_pos hd,finsum_mem_eq_finite_toFinset_sum _ hset]
  rw [integral_finsetSum _ fun u hu => (hi u (hset.mem_toFinset.mp hu).1).const_mul _]
  simp_rw [integral_const_mul]

theorem bm32_buyerRent_sum {E : Type*} [Fintype E] (D : Set ℝ) (hd : D.Finite) (F : E → ℝ → ℝ) (v : ℝ) :
    buyerRent D (fun u => ∑ e, F e u) v = ∑ e, buyerRent D (F e) v := by
  classical
  simp only [buyerRent, if_pos hd, finsum_mem_eq_finite_toFinset_sum _
    (show {u : ℝ | u ∈ D ∧ u < v}.Finite from hd.subset fun _ h => h.1), Finset.mul_sum]
  exact Finset.sum_comm

theorem bm32_sellerRent_sum {E : Type*} [Fintype E] (D : Set ℝ) (hd : D.Finite) (F : E → ℝ → ℝ) (v : ℝ) :
    sellerRent D (fun u => ∑ e, F e u) v = ∑ e, sellerRent D (F e) v := by
  classical
  simp only [sellerRent, if_pos hd, finsum_mem_eq_finite_toFinset_sum _
    (show {u : ℝ | u ∈ D ∧ v < u}.Finite from hd.subset fun _ h => h.1), Finset.mul_sum]
  exact Finset.sum_comm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

noncomputable def bm32BV (α : ℝ) (D : Set ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  (1+α)*v*f v - α*buyerRent D f v
noncomputable def bm32SC (α : ℝ) (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  (1+α)*c*f c + α*sellerRent D f c

theorem bm32_BV_int {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : BM32Atomic μ) (α : ℝ) (D : Set ℝ) (hd : D.Finite)
    (f : X → ℝ → ℝ) (v : ℝ) :
    (∫ x, bm32BV α D (f x) v ∂μ) = bm32BV α D (fun u => ∫ x, f x u ∂μ) v := by
  unfold bm32BV
  rw [bm32_buyerRent_integral D hd _ (fun _ _ => bm32_atomic_int h _) v,
      integral_sub (bm32_atomic_int h _) (bm32_atomic_int h _)]
  simp_rw [integral_const_mul]

theorem bm32_SC_int {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : BM32Atomic μ) (α : ℝ) (D : Set ℝ) (hd : D.Finite)
    (f : X → ℝ → ℝ) (v : ℝ) :
    (∫ x, bm32SC α D (f x) v ∂μ) = bm32SC α D (fun u => ∫ x, f x u ∂μ) v := by
  unfold bm32SC
  rw [bm32_sellerRent_integral D hd _ (fun _ _ => bm32_atomic_int h _) v,
      integral_add (bm32_atomic_int h _) (bm32_atomic_int h _)]
  simp_rw [integral_const_mul]

theorem bm32_BV_sum {E : Type*} [Fintype E] (α : ℝ) (D : Set ℝ) (hd : D.Finite)
    (f : E → ℝ → ℝ) (v : ℝ) : bm32BV α D (fun u => ∑ e, f e u) v = ∑ e, bm32BV α D (f e) v := by
  simp [bm32BV,bm32_buyerRent_sum D hd f,Finset.mul_sum,Finset.sum_sub_distrib]

theorem bm32_SC_sum {E : Type*} [Fintype E] (α : ℝ) (D : Set ℝ) (hd : D.Finite)
    (f : E → ℝ → ℝ) (v : ℝ) : bm32SC α D (fun u => ∑ e, f e u) v = ∑ e, bm32SC α D (f e) v := by
  simp [bm32SC,bm32_sellerRent_sum D hd f,Finset.mul_sum,Finset.sum_add_distrib]

theorem bm32_typewise_account {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} {b s : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure b] [IsFiniteMeasure s]
    (hμ : BM32Atomic μ) (hb : BM32Atomic b) (hs : BM32Atomic s) (α : ℝ)
    (DB DS : Set ℝ) (hdB : DB.Finite) (hdS : DS.Finite) (q : X → ℝ → ℝ → ℝ) :
    (∫ x, ∫ v, typewise α DB DS s (q x) v ∂b ∂μ) =
      (∫ v, bm32BV α DB (fun t => ∫ x, ∫ c, q x t c ∂s ∂μ) v ∂b) -
      ∫ c, bm32SC α DS (fun t => ∫ x, ∫ v, q x v t ∂b ∂μ) c ∂s := by
  have swap (x : X) : (∫ v, ∫ c, bm32SC α DS (q x v) c ∂s ∂b) =
      ∫ c, bm32SC α DS (fun t => ∫ v, q x v t ∂b) c ∂s := by
    rw [bm32_atomic_swap hb hs]
    simp_rw [bm32_SC_int hb α DS hdS (q x)]
  have spl (x : X) : (∫ v, typewise α DB DS s (q x) v ∂b) =
      (∫ v, bm32BV α DB (fun t => ∫ c, q x t c ∂s) v ∂b) -
      ∫ c, bm32SC α DS (fun t => ∫ v, q x v t ∂b) c ∂s := by
    change (∫ v, bm32BV α DB (fun t => ∫ c, q x t c ∂s) v - (∫ c, bm32SC α DS (q x v) c ∂s) ∂b) = _
    rw [integral_sub (bm32_atomic_int hb _) (bm32_atomic_int hb _),swap]
  simp_rw [spl]
  rw [integral_sub (bm32_atomic_int hμ _) (bm32_atomic_int hμ _),bm32_atomic_swap hμ hb,bm32_atomic_swap hμ hs]
  congr 1
  · apply integral_congr_ae
    exact ae_of_all _ (fun v => bm32_BV_int hμ α DB hdB (fun x t => ∫ c, q x t c ∂s) v)
  · apply integral_congr_ae
    exact ae_of_all _ (fun c => bm32_SC_int hμ α DS hdS (fun x t => ∫ v, q x v t ∂b) c)

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_resample_marginal {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ) :
    MeasurePreserving upd (ν.prod μ) μ := by
  have step := ev.prod (MeasurePreserving.id μ)
  refine ⟨mu,?_⟩
  rw [← step.map_eq,Measure.map_map mu step.measurable]
  exact sel.map_eq

theorem bm38_weighted_interim_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (eval : X → ℝ) (upd : ℝ × X → X)
    (ev : MeasurePreserving eval μ ν) (mu : Measurable upd)
    (sel : MeasurePreserving (fun p : X × X => upd (eval p.1,p.2)) (μ.prod μ) μ)
    (fixval : ∀ t θ, eval (upd (t,θ)) = t) (g : ℝ → ℝ) (hg : Measurable g) (q : X → ℝ)
    (hq : Measurable q) (hi : Integrable (fun θ => g (eval θ) * q θ) μ) :
    ∫ θ, g (eval θ) * q θ ∂μ = ∫ t, g t * (∫ θ, q (upd (t,θ)) ∂μ) ∂ν := by
  have h := bm38_resample_marginal eval upd ev mu sel
  let f (x : X) := g (eval x)*q x
  have m : Measurable f := (hg.comp ev.measurable).mul hq
  have hi' := (h.integrable_comp m.aestronglyMeasurable).mpr hi
  change (∫ θ, f θ ∂μ) = _
  calc
    _ = ∫ p, f (upd p) ∂ν.prod μ := by
      conv_lhs => rw [← h.map_eq]
      exact integral_map h.measurable.aemeasurable m.aestronglyMeasurable
    _ = ∫ t, ∫ θ, f (upd (t,θ)) ∂μ ∂ν := integral_prod _ hi'
    _ = _ := by simp_rw [f,fixval,integral_const_mul]

private theorem no_edge {B S : Type*} {I : Market B S} (hI : I.IsValid) (A : Mechanism I) (θ : Profile B S)
    {e : B × S} (he : e ∉ I.edges) : A.x e θ = 0 := by
  have hh : {ω : unitInterval | e ∈ A.alloc θ ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω h => he ((hI.family_matching _ (A.alloc_mem θ ω)).1 h)
  simp [Mechanism.x,hh]
open Classical in
theorem bm38_weight_split {B S : Type*} [Fintype B] [Fintype S] {I : Market B S} (hI : I.IsValid)
    (A : Mechanism I) (θ : Profile B S) (b : B → ℝ) (s : S → ℝ) :
    ∑ e : I.edges, (b e.1.1 - s e.1.2)*A.x e θ = (∑ i, b i * A.xB i θ) - ∑ j, s j * A.xS j θ := by
  classical
  let f (e : B × S) := (b e.1-s e.2)*A.x e θ
  have sub : Function.support f ⊆ I.edges := by
    intro e h
    by_contra hn
    exact h (by simp [f,no_edge hI A θ hn])
  calc
    _ = ∑ e : B × S, f e := by
      simpa only [tsum_fintype] using (tsum_subtype_eq_of_support_subset sub)
    _ = _ := by
      simp only [f,sub_mul,Fintype.sum_prod_type,Finset.sum_sub_distrib,Mechanism.xB,Mechanism.xS,
        tsum_fintype,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => s j * A.x (i,j) θ)]

open Classical in
theorem bm38_weight_interim {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (gB : B → ℝ → ℝ) (gS : S → ℝ → ℝ) (mb : ∀ i, Measurable (gB i)) (ms : ∀ j, Measurable (gS j))
    (ib : ∀ i, Integrable (gB i) (I.buyerLaw i)) (is : ∀ j, Integrable (gS j) (I.sellerLaw j)) :
    Integrable (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) (typeMeasure I) ∧
    (∫ θ : Profile B S, ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ ∂typeMeasure I) =
    (∑ i, ∫ t, gB i t * A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, gS j t * A.interimXS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have margB (i) : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
  have margS (j) : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
  have bound (e) (θ) : ‖A.x e θ‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A.x e θ from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hb (i) : Integrable (fun θ : Profile B S => gB i (θ.1 i)*A.xB i θ) (typeMeasure I) := by
    simp_rw [Mechanism.xB,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro j _
    apply (((margB i).integrable_comp (mb i).aestronglyMeasurable).mpr (ib i)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have hs (j) : Integrable (fun θ : Profile B S => gS j (θ.2 j)*A.xS j θ) (typeMeasure I) := by
    simp_rw [Mechanism.xS,tsum_fintype,Finset.mul_sum]
    apply integrable_finsetSum; intro i _
    apply (((margS j).integrable_comp (ms j).aestronglyMeasurable).mpr (is j)).mul_bdd (bm_meas_x A _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (bound _)
  have eq : (fun θ : Profile B S => ∑ e : I.edges, (gB e.1.1 (θ.1 e.1.1) - gS e.1.2 (θ.2 e.1.2))*A.x e θ) =
      fun θ => (∑ i, gB i (θ.1 i)*A.xB i θ) - ∑ j, gS j (θ.2 j)*A.xS j θ :=
    funext fun θ => bm38_weight_split hI A θ (fun i => gB i (θ.1 i)) (fun j => gS j (θ.2 j))
  rw [eq]
  have h1 := integrable_finsetSum Finset.univ (fun i _ => hb i)
  have h2 := integrable_finsetSum Finset.univ (fun j _ => hs j)
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,integral_finsetSum _ (fun i _ => hb i),integral_finsetSum _ (fun j _ => hs j)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply bm38_weighted_interim_one _ (fun p => updateBuyer p.2 i p.1) (margB i) _ (bm_resampleB I hI i)
      _ _ (mb i) _ (bm_meas_xB A i) (hb i)
    · unfold updateBuyer; fun_prop
    · intro t θ; simp [updateBuyer]
  · apply Finset.sum_congr rfl
    intro j _
    apply bm38_weighted_interim_one _ (fun p => updateSeller p.2 j p.1) (margS j) _ (bm_resampleS I hI j)
      _ _ (ms j) _ (bm_meas_xS A j) (hs j)
    · unfold updateSeller; fun_prop
    · intro t θ; simp [updateSeller]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm38_rev_marginal {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (A : Mechanism I) (ha : A.Admissible) :
    A.Rev = (∑ i, ∫ t, A.interimPayB i t ∂I.buyerLaw i) + ∑ j, ∫ t, A.interimPayS j t ∂I.sellerLaw j := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  rw [bm6_rev_interim I hI A ha]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have upd : Measurable (fun p : ℝ × Profile B S => updateBuyer p.2 i p.1) := by unfold updateBuyer; fun_prop
    have mf : StronglyMeasurable (A.interimPayB i) :=
      ((A.pay_meas (.inl i)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
  · apply Finset.sum_congr rfl
    intro j _
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have upd : Measurable (fun p : ℝ × Profile B S => updateSeller p.2 j p.1) := by unfold updateSeller; fun_prop
    have mf : StronglyMeasurable (A.interimPayS j) :=
      ((A.pay_meas (.inr j)).comp upd).stronglyMeasurable.integral_prod_right'
    conv_rhs => rw [← ev.map_eq]
    exact (integral_map ev.measurable.aemeasurable mf.aestronglyMeasurable).symm
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm38_prob_type (hI : I.IsValid) : IsProbabilityMeasure (typeMeasure I) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  unfold typeMeasure
  infer_instance

theorem bm38_x_abs (A : Mechanism I) (e : B × S) (θ : Profile B S) : |A.x e θ| ≤ 1 := by
  unfold Mechanism.x
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)

theorem bm38_xB_abs (A : Mechanism I) (i : B) (θ : Profile B S) : |A.xB i θ| ≤ Fintype.card S := by
  simp only [Mechanism.xB,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun j _ => bm38_x_abs A (i,j) θ))

theorem bm38_xS_abs (A : Mechanism I) (j : S) (θ : Profile B S) : |A.xS j θ| ≤ Fintype.card B := by
  simp only [Mechanism.xS,tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bm38_x_abs A (i,j) θ))

theorem bm38_interimB_meas (A : Mechanism I) (hI : I.IsValid) (i : B) : Measurable (A.interimXB i) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateBuyer p.2 i p.1 := by
    unfold updateBuyer
    fun_prop
  exact ((bm_meas_xB A i).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimS_meas (A : Mechanism I) (hI : I.IsValid) (j : S) : Measurable (A.interimXS j) := by
  classical
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hm : Measurable fun p : ℝ × Profile B S => updateSeller p.2 j p.1 := by
    unfold updateSeller
    fun_prop
  exact ((bm_meas_xS A j).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem bm38_interimB_abs (A : Mechanism I) (hI : I.IsValid) (i : B) (t : ℝ) :
    |A.interimXB i t| ≤ Fintype.card S := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXB,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xB i (updateBuyer θ i t))
      (ae_of_all _ fun θ => bm38_xB_abs A i _)

theorem bm38_interimS_abs (A : Mechanism I) (hI : I.IsValid) (j : S) (t : ℝ) :
    |A.interimXS j t| ≤ Fintype.card B := by
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  simpa only [Mechanism.interimXS,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=typeMeasure I) (f:=fun θ => A.xS j (updateSeller θ j t))
      (ae_of_all _ fun θ => bm38_xS_abs A j _)

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm38_int_pay (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) :
    (∀ i, Integrable (A.interimPayB i) (I.buyerLaw i)) ∧ ∀ j, Integrable (A.interimPayS j) (I.sellerLaw j) := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hi (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure I) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable,lt_of_le_of_lt (lintegral_mono ?_) ha.1⟩
    intro θ; change ‖A.pay θ u‖ₑ ≤ ∑' z, ENNReal.ofReal |A.pay θ z|
    simp_rw [← Real.enorm_eq_ofReal_abs]; exact ENNReal.le_tsum u
  constructor
  · intro i
    have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have hp := bm38_resample_marginal _ (fun p => updateBuyer p.2 i p.1) ev
      (by unfold updateBuyer; fun_prop) (bm_resampleB I hI i)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inl i))).integral_prod_left
  · intro j
    have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    have hp := bm38_resample_marginal _ (fun p => updateSeller p.2 j p.1) ev
      (by unfold updateSeller; fun_prop) (bm_resampleS I hI j)
    exact ((hp.integrable_comp (A.pay_meas _).aestronglyMeasurable).mpr (hi (.inr j))).integral_prod_left

theorem bm38_lag_account (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) (α : ℝ)
    (ib : ∀ i, Integrable (fun t : ℝ => t) (I.buyerLaw i)) (is : ∀ j, Integrable (fun t : ℝ => t) (I.sellerLaw j)) :
    A.GFT + α*A.Rev = (∑ i, ∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) +
      ∑ j, ∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j := by
  classical
  obtain ⟨pb,ps⟩ := bm38_int_pay hI A ha
  have hb (i) : Integrable (fun t => t*A.interimXB i t) (I.buyerLaw i) :=
    (ib i).mul_bdd (bm38_interimB_meas A hI i).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimB_abs A hI i t)
  have hs (j) : Integrable (fun t => t*A.interimXS j t) (I.sellerLaw j) :=
    (is j).mul_bdd (bm38_interimS_meas A hI j).aestronglyMeasurable (ae_of_all _ fun t => bm38_interimS_abs A hI j t)
  have g := (bm38_weight_interim I hI A (fun _ t => t) (fun _ t => t) (fun _ => measurable_id) (fun _ => measurable_id) ib is).2
  have g' : A.GFT = (∑ i, ∫ t, t*A.interimXB i t ∂I.buyerLaw i) - ∑ j, ∫ t, t*A.interimXS j t ∂I.sellerLaw j := by simpa only [Mechanism.GFT,Mechanism.gftIntegrand,tsum_fintype] using g
  have bb i : (∫ t, t*A.interimXB i t + α*A.interimPayB i t ∂I.buyerLaw i) =
      (∫ t, t*A.interimXB i t ∂I.buyerLaw i) + α*∫ t, A.interimPayB i t ∂I.buyerLaw i := by
    rw [integral_add (hb i) ((pb i).const_mul α), integral_const_mul]
  have ss j : (∫ t, -(t*A.interimXS j t) + α*A.interimPayS j t ∂I.sellerLaw j) =
      -(∫ t, t*A.interimXS j t ∂I.sellerLaw j) + α*∫ t, A.interimPayS j t ∂I.sellerLaw j := by
    rw [integral_add (f := fun t => -(t*A.interimXS j t)) (g := fun t => α*A.interimPayS j t) (hs j).neg ((ps j).const_mul α),
      integral_neg, integral_const_mul]
  rw [g',bm38_rev_marginal I hI A ha]
  simp only [bb,ss,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  ring
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm32_sides (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) (α : ℝ)
    (D : B ⊕ S → Set ℝ) (hd : ∀ u, (D u).Finite)
    (hLaw : ∀ u, ∀ᵐ t ∂I.law u, t ∈ D u) (hdom : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D)
    (henv : A.IsNormalizedEnvelope D) :
    A.GFT + α*A.Rev =
      (∑ i, ∫ v, bm32BV α (D (.inl i)) (A.interimXB i) v ∂I.buyerLaw i) -
      ∑ j, ∫ c, bm32SC α (D (.inr j)) (A.interimXS j) c ∂I.sellerLaw j := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hb (i : B) (f : ℝ → ℝ) : Integrable f (I.buyerLaw i) := bm6_int_any (μ:=I.buyerLaw i) (hd (.inl i)) (hLaw (.inl i)) f
  have hs (j : S) (f : ℝ → ℝ) : Integrable f (I.sellerLaw j) := bm6_int_any (μ:=I.sellerLaw j) (hd (.inr j)) (hLaw (.inr j)) f
  rw [bm38_lag_account hI A ha α (fun i => hb i _) (fun j => hs j _)]
  have bx (i : B) : (∫ t, t*A.interimXB i t+α*A.interimPayB i t ∂I.buyerLaw i) =
      ∫ t, bm32BV α (D (.inl i)) (A.interimXB i) t ∂I.buyerLaw i := by
    apply integral_congr_ae
    filter_upwards [hLaw (.inl i)] with v hv
    rw [bm_intpayB hI D hdom A henv i v hv]
    unfold bm32BV buyerEnvelopePay
    ring
  have sx (j : S) : (∫ t, -(t*A.interimXS j t)+α*A.interimPayS j t ∂I.sellerLaw j) =
      -(∫ t, bm32SC α (D (.inr j)) (A.interimXS j) t ∂I.sellerLaw j) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hLaw (.inr j)] with c hc
    rw [bm_intpayS hI D hdom A henv j c hc]
    unfold bm32SC sellerEnvelopePay
    ring
  simp only [bx,sx,Finset.sum_neg_distrib,sub_eq_add_neg]

end BilatMatch
end

section
namespace BilatMatch
noncomputable def bm32Pair {B S : Type*} {I : Market B S} (A : Mechanism I) (e : B × S)
    (ω : Profile B S) (v c : ℝ) : ℝ := A.x e (updateSeller (updateBuyer ω e.1 v) e.2 c)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

private theorem bm32_expect_resampled {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hx : BM32Atomic μ) (hy : BM32Atomic ν)
    {u : Y × X → X} (h : MeasurePreserving u (ν.prod μ) μ) {f : X → ℝ} (hm : Measurable f) :
    (∫ x, f x ∂μ) = ∫ x, ∫ y, f (u (y,x)) ∂ν ∂μ := by
  calc
    _ = ∫ p, f (u p) ∂ν.prod μ := by
      conv_lhs => rw [←h.map_eq]
      exact integral_map h.measurable.aemeasurable hm.aestronglyMeasurable
    _ = ∫ y, ∫ x, f (u (y,x)) ∂μ ∂ν := integral_prod _ (bm32_atomic_int (bm32_atomic_prod hy hx) _)
    _ = _ := bm32_atomic_swap hy hx _

variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm32_interim_pairB (hI : I.IsValid) (A : Mechanism I)
    (hμ : BM32Atomic (typeMeasure I)) (_hB : ∀ i, BM32Atomic (I.buyerLaw i))
    (hS : ∀ j, BM32Atomic (I.sellerLaw j)) (i : B) (v : ℝ) :
    A.interimXB i v = ∑ j, ∫ ω, ∫ c, bm32Pair A (i,j) ω v c ∂I.sellerLaw j ∂typeMeasure I := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  simp only [Mechanism.interimXB,Mechanism.xB,tsum_fintype]
  rw [integral_finsetSum _ (fun _ _ => bm32_atomic_int hμ _)]
  apply Finset.sum_congr rfl
  intro j _
  have ev : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
  have hp := bm38_resample_marginal _ (fun p => updateSeller p.2 j p.1) ev
    (by unfold updateSeller; fun_prop) (bm_resampleS I hI j)
  exact bm32_expect_resampled hμ (hS j) hp ((bm_meas_x A (i,j)).comp (bm_meas_updateB i v))

theorem bm32_interim_pairS (hI : I.IsValid) (A : Mechanism I)
    (hμ : BM32Atomic (typeMeasure I)) (hB : ∀ i, BM32Atomic (I.buyerLaw i))
    (_hS : ∀ j, BM32Atomic (I.sellerLaw j)) (j : S) (c : ℝ) :
    A.interimXS j c = ∑ i, ∫ ω, ∫ v, bm32Pair A (i,j) ω v c ∂I.buyerLaw i ∂typeMeasure I := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  simp only [Mechanism.interimXS,Mechanism.xS,tsum_fintype]
  rw [integral_finsetSum _ (fun _ _ => bm32_atomic_int hμ _)]
  apply Finset.sum_congr rfl
  intro i _
  have ev : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
  have hp := bm38_resample_marginal _ (fun p => updateBuyer p.2 i p.1) ev
    (by unfold updateBuyer; fun_prop) (bm_resampleB I hI i)
  exact bm32_expect_resampled hμ (hB i) hp ((bm_meas_x A (i,j)).comp (bm_meas_updateS j c))

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm32_pair_objective (hI : I.IsValid) (A : Mechanism I) (ha : A.Admissible) (α : ℝ)
    (D : B ⊕ S → Set ℝ) (hd : ∀ u, (D u).Finite)
    (hLaw : ∀ u, ∀ᵐ t ∂I.law u, t ∈ D u) (hdom : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D)
    (henv : A.IsNormalizedEnvelope D) :
    A.GFT + α*A.Rev = ∑ e : B × S, ∫ ω, ∫ v, typewise α (D (.inl e.1)) (D (.inr e.2))
      (I.sellerLaw e.2) (bm32Pair A e ω) v ∂I.buyerLaw e.1 ∂typeMeasure I := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := bm38_prob_type hI
  have hμ : BM32Atomic (typeMeasure I) := ⟨_,bm6_dom_finite D hd,hdom⟩
  have hb (i : B) : BM32Atomic (I.buyerLaw i) := ⟨_,hd (.inl i),hLaw (.inl i)⟩
  have hs (j : S) : BM32Atomic (I.sellerLaw j) := ⟨_,hd (.inr j),hLaw (.inr j)⟩
  let b (i : B) (j : S) (v : ℝ) := ∫ ω, ∫ c, bm32Pair A (i,j) ω v c ∂I.sellerLaw j ∂typeMeasure I
  let s (i : B) (j : S) (c : ℝ) := ∫ ω, ∫ v, bm32Pair A (i,j) ω v c ∂I.buyerLaw i ∂typeMeasure I
  let V (i : B) (j : S) := ∫ v, bm32BV α (D (.inl i)) (b i j) v ∂I.buyerLaw i
  let C (i : B) (j : S) := ∫ c, bm32SC α (D (.inr j)) (s i j) c ∂I.sellerLaw j
  have bp (i : B) : A.interimXB i = fun v => ∑ j, b i j v := funext (bm32_interim_pairB hI A hμ hb hs i)
  have sp (j : S) : A.interimXS j = fun c => ∑ i, s i j c := funext (bm32_interim_pairS hI A hμ hb hs j)
  have bval (i : B) : (∫ t, bm32BV α (D (.inl i)) (A.interimXB i) t ∂I.buyerLaw i) = ∑ j, V i j := by
    rw [bp]
    simp_rw [bm32_BV_sum α _ (hd (.inl i)) (b i)]
    exact integral_finsetSum _ (fun _ _ => bm32_atomic_int (hb i) _)
  have sval (j : S) : (∫ t, bm32SC α (D (.inr j)) (A.interimXS j) t ∂I.sellerLaw j) = ∑ i, C i j := by
    rw [sp]
    simp_rw [bm32_SC_sum α _ (hd (.inr j)) (fun i => s i j)]
    exact integral_finsetSum _ (fun _ _ => bm32_atomic_int (hs j) _)
  have em (e : B × S) : (∫ ω, ∫ v, typewise α (D (.inl e.1)) (D (.inr e.2))
      (I.sellerLaw e.2) (bm32Pair A e ω) v ∂I.buyerLaw e.1 ∂typeMeasure I) = V e.1 e.2-C e.1 e.2 := by
    cases e with
    | mk i j => exact bm32_typewise_account hμ (hb i) (hs j) α _ _ (hd (.inl i)) (hd (.inr j)) (bm32Pair A (i,j))
  rw [bm32_sides hI A ha α D hd hLaw hdom henv]
  simp only [bval,sval,em,Fintype.sum_prod_type,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun j i => C i j)]
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm32_canonical_spec (J : Market B S) (hJ : J.IsValid) (rank : Set (B × S) → ℕ)
    (w : Set (B × S) → ℝ) : IsCanonicalMax J rank w (canonicalMax J rank w) := by
  classical
  let F := J.family.toFinset
  have hF : F.Nonempty := by simpa [F] using hJ.family_nonempty
  obtain ⟨P,hP,hw⟩ := F.exists_max_image w hF
  let T := F.filter (fun M => w M = w P)
  have hT : T.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨Q,hQ,hc⟩ := T.exists_min_image Set.ncard hT
  let V := T.filter (fun M => M.ncard = Q.ncard)
  have hV : V.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨hQ,rfl⟩⟩
  obtain ⟨R,hR,hr⟩ := V.exists_min_image rank hV
  have hRT := (Finset.mem_filter.mp hR).1
  have hRF := (Finset.mem_filter.mp hRT).1
  have hwR := (Finset.mem_filter.mp hRT).2
  have hcR := (Finset.mem_filter.mp hR).2
  apply Classical.epsilon_spec (p := IsCanonicalMax J rank w)
  refine ⟨R,by simpa [F] using hRF, ?_, ?_, ?_⟩
  · intro M hM
    simpa [hwR] using hw M (by simpa [F] using hM)
  · intro M hM hwt
    rw [hcR]
    exact hc M (Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩)
  · intro M hM hwt hct
    exact hr M (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩,hct.trans hcR⟩)

/-- If the old winner gets the largest possible weight increment, it still wins, even on ties. -/
private theorem stable_winner (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ)
    (hi : IsTieOrder I rank) (f g : Set (B×S) → ℝ) (δ : ℝ)
    (hall : ∀ N ∈ I.family, g N ≤ f N + δ)
    (hwin : g (canonicalMax I rank f) = f (canonicalMax I rank f) + δ) :
    canonicalMax I rank f = canonicalMax I rank g := by
  let M := canonicalMax I rank f
  let N := canonicalMax I rank g
  have hm := bm32_canonical_spec I hI rank f
  have hn := bm32_canonical_spec I hI rank g
  have hf : f N = f M := by
    have h₁ : g M ≤ g N := hn.2.1 M hm.1
    have h₂ := hall N hn.1
    have h₃ : f N ≤ f M := hm.2.1 N hn.1
    change g M = f M + δ at hwin
    linarith
  have hg : g M = g N := by
    apply le_antisymm (hn.2.1 M hm.1)
    change g M = f M + δ at hwin
    linarith only [hf,hwin,hall N hn.1]
  have hc : M.ncard = N.ncard := le_antisymm (hm.2.2.1 N hn.1 hf) (hn.2.2.1 M hm.1 hg)
  exact hi hm.1 hn.1 (le_antisymm (hm.2.2.2 N hn.1 hf hc.symm) (hn.2.2.2 M hm.1 hg hc))

open Classical in
private theorem increment_formula {K : Type*} (M : Set (B×S)) (k : B×S → K) (i : K)
    (hunique : ∀ e ∈ M, ∀ e' ∈ M, k e = k e' → e = e')
    (θ θ' : Profile B S) (δ : ℝ)
    (hdiff : ∀ e : B×S, θ'.1 e.1 - θ'.2 e.2 =
      (θ.1 e.1 - θ.2 e.2) + (if k e = i then δ else 0)) :
    matchingGFT M θ' = matchingGFT M θ + if ∃ e ∈ M, k e = i then δ else 0 := by
  classical
  simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib]
  congr 1
  split_ifs with he
  · obtain ⟨a,ha,hka⟩ := he
    rw [Finset.sum_eq_single a,if_pos hka]
    · intro b hb hba
      exact if_neg fun h => hba (hunique b (by simpa using hb) a ha (h.trans hka.symm))
    · intro hn
      exact (hn (by simpa using ha)).elim
  · apply Finset.sum_eq_zero
    intro a ha
    exact if_neg fun h => he ⟨a,by simpa using ha,h⟩

open Classical in
private theorem keep_edge (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ) (hi : IsTieOrder I rank)
    (e : B×S) (θ θ' : Profile B S) {K : Type*} (k : B×S → K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hunique : ∀ M ∈ I.family, ∀ a ∈ M, ∀ b ∈ M, k a = k b → a = b)
    (hdiff : ∀ a : B×S, θ'.1 a.1 - θ'.2 a.2 =
      (θ.1 a.1 - θ.2 a.2) + (if k a = k e then δ else 0))
    (he : e ∈ firstBestMatching I rank θ) : e ∈ firstBestMatching I rank θ' := by
  let f := fun M => matchingGFT M θ
  let g := fun M => matchingGFT M θ'
  change e ∈ canonicalMax I rank f at he
  change e ∈ canonicalMax I rank g
  rw [← stable_winner I hI rank hi f g δ]
  · exact he
  · intro M hM
    change matchingGFT M θ' ≤ matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff]
    split_ifs <;> linarith
  · let M := canonicalMax I rank f
    have hM := (bm32_canonical_spec I hI rank f).1
    change matchingGFT M θ' = matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff, if_pos ⟨e, he, rfl⟩]

end BilatMatch
open BilatMatch

theorem bm32_caps {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (rank : Set (B × S) → ℕ) (hrank : IsTieOrder I rank) (e : B × S) (ω : Profile B S) :
    (∀ v : ℝ, IsLowerSet (firstBestCap I rank e ω v)) ∧
    (∀ v v' : ℝ, v ≤ v' → firstBestCap I rank e ω v ⊆ firstBestCap I rank e ω v') := by
  classical
  constructor
  · intro v c c' hcc' he
    apply keep_edge I hI rank hrank e _ _ Prod.snd (c - c') (sub_nonneg.mpr hcc')
      (fun M hM a ha b hb hab => (hI.family_matching M hM).2 a ha b hb (Or.inr hab)) _ he
    intro a
    by_cases h : a.2 = e.2
    · simp [updateBuyer,updateSeller,Function.update,h]
    · simp [updateBuyer,updateSeller,Function.update,h]
  · intro v v' hv c he
    apply keep_edge I hI rank hrank e _ _ Prod.fst (v' - v) (sub_nonneg.mpr hv)
      (fun M hM a ha b hb hab => (hI.family_matching M hM).2 a ha b hb (Or.inl hab)) _ he
    intro a
    by_cases h : a.1 = e.1
    · simp [updateBuyer,updateSeller,Function.update,h]
    · simp [updateBuyer,updateSeller,Function.update,h]
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm32_finite_profiles (D : B ⊕ S → Set ℝ) (hd : ∀ u, (D u).Finite) : (domainProfiles D).Finite :=
  (Set.Finite.pi' fun i => hd (.inl i)).prod (Set.Finite.pi' fun j => hd (.inr j))

private theorem measurable_on_finite {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {s : Set T} (hs : s.Finite) (f : T → ℝ) (hf : ∀ x ∉ s, f x = 0) : Measurable f := by
  intro v _
  by_cases h : (0 : ℝ) ∈ v
  · apply MeasurableSet.of_compl
    apply Set.Finite.measurableSet (hs.subset ?_)
    intro x hx
    by_contra hn
    exact hx (show f x ∈ v by simpa [hf x hn] using h)
  · apply Set.Finite.measurableSet (hs.subset ?_)
    intro x hx
    by_contra hn
    exact h ((hf x hn) ▸ hx)

open Classical in
noncomputable def bm32_thin (hI : I.IsValid) (X : B × S → Profile B S → ℝ)
    (mX : ∀ e, Measurable (X e)) (hs : ∀ θ, ∃ M ∈ I.family, {e | 0 < X e θ} ⊆ M) : Mechanism I where
  alloc θ ω := {e | (ω : ℝ) < X e θ}
  alloc_mem θ ω := by
    obtain ⟨M,hM,hm⟩ := hs θ
    exact hI.family_downward _ hM _ (fun _ hx => hm (lt_of_le_of_lt ω.property.1 hx))
  alloc_meas e := measurableSet_lt (measurable_subtype_coe.comp measurable_snd) ((mX e).comp measurable_fst)
  pay _ _ := 0
  pay_meas _ := measurable_const

theorem bm32_realize (hI : I.IsValid) (D : B ⊕ S → Set ℝ) (hd : ∀ u, (D u).Finite)
    (X : B × S → Profile B S → ℝ) (h0 : ∀ e θ, θ ∉ domainProfiles D → X e θ = 0)
    (hX : ∀ e θ, X e θ ∈ Icc 0 1) (hs : ∀ θ, ∃ M ∈ I.family, {e | 0 < X e θ} ⊆ M) :
    ∃ A : Mechanism I, ∀ e θ, A.x e θ = X e θ := by
  let mX (e) := measurable_on_finite (bm32_finite_profiles D hd) (X e) (h0 e)
  refine ⟨bm32_thin hI X mX hs,?_⟩
  intro e θ
  let x : unitInterval := ⟨X e θ, hX e θ⟩
  change (volume (Iio x)).toReal = X e θ
  rw [unitInterval.volume_Iio,ENNReal.toReal_ofReal (hX e θ).1]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
private theorem compact_aux {μ : Measure ℝ} {D : Set ℝ} (hd : IsAuxDomain μ D) : IsCompact D := by
  rcases hd.1 with ⟨h,_⟩|⟨a,b,_,rfl⟩
  · exact h.isCompact
  · exact isCompact_Icc

private theorem rent_le {μ : Measure ℝ} {DB : Set ℝ} (hd : IsAuxDomain μ DB)
    (f g : ℝ → ℝ) (hf : MonotoneOn f DB) (hg : MonotoneOn g DB)
    (v : ℝ) (hv : v ∈ DB) (h : ∀ u ∈ DB, u ≤ v → f u ≤ g u) : buyerRent DB f v ≤ buyerRent DB g v := by
  classical
  unfold buyerRent
  split_ifs with hfin
  · have hset : {d : ℝ | d ∈ DB ∧ d < v}.Finite := hfin.subset (fun _ hz => hz.1)
    rw [finsum_mem_eq_finite_toFinset_sum _ hset,finsum_mem_eq_finite_toFinset_sum _ hset]
    apply Finset.sum_le_sum
    intro u hu
    have hh := hset.mem_toFinset.mp hu
    refine mul_le_mul_of_nonneg_left (h u hh.1 hh.2.le) (sub_nonneg.mpr ?_)
    exact le_csInf ⟨v,hv,hh.2⟩ (fun _ hx => hx.2.le)
  · obtain ⟨a,b,hab,rfl⟩ := hd.1.resolve_left (fun x => hfin x.1)
    rw [csInf_Icc hab]
    have sub : uIcc a v ⊆ Icc a b := by
      rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2
    apply intervalIntegral.integral_mono_on hv.1 ((hf.mono sub).intervalIntegrable)
      ((hg.mono sub).intervalIntegrable)
    intro u hu
    exact h u ⟨hu.1,hu.2.trans hv.2⟩ hu.2

theorem bm32_cap_correction {ν μ : Measure ℝ} [IsFiniteMeasure μ]
    {DB DS : Set ℝ} (hB : IsAuxDomain ν DB) (hS : IsAuxDomain μ DS)
    {z : Set ℝ → ℝ → ℝ → ℝ} (hz : IsCapCompatible DB DS z)
    (K : ℝ → Set ℝ) (hcap : ∀ t ∈ DB, IsCap DS (K t)) (hn : MonotoneOn K DB)
    {α : ℝ} (hα : 0 ≤ α) {v : ℝ} (hv : v ∈ DB) :
    typewise α DB DS μ (z (K v)) v ≤ typewise α DB DS μ (fun t c => z (K t) t c) v := by
  have hs : ∀ᵐ c ∂μ, c ∈ DS := mem_ae_iff.mpr hS.2
  have intg (t) (ht : t ∈ DB) (u) (hu : u ∈ DB) : Integrable (z (K t) u) μ := by
    have m : IntegrableOn (z (K t) u) DS μ :=
      ((hz _ (hcap _ ht)).2.2.2.1 _ hu).integrableOn_isCompact (compact_aux hS)
    simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] using m
  have up (t) (ht : t ∈ DB) (u) (hu : u ∈ DB) (w) (hw : w ∈ DB) (huw : u ≤ w) :
      ∫ c, z (K u) t c ∂μ ≤ ∫ c, z (K w) t c ∂μ := by
    exact integral_mono_ae (intg _ hu _ ht) (intg _ hw _ ht) (hs.mono fun c hc =>
      (hz _ (hcap _ hu)).2.2.2.2 _ (hcap _ hw) (hn hu hw huw) _ ht _ hc)
  have monoF (u) (hu : u ∈ DB) : MonotoneOn (fun t => ∫ c, z (K u) t c ∂μ) DB := by
    intro a ha b hb hab
    exact integral_mono_ae (intg _ hu _ ha) (intg _ hu _ hb) (hs.mono fun c hc =>
      (hz _ (hcap _ hu)).2.2.1 c hc ha hb hab)
  have monoA : MonotoneOn (fun t => ∫ c, z (K t) t c ∂μ) DB := by
    intro a ha b hb hab
    exact ((monoF a ha) ha hb hab).trans (up b hb a ha b hb hab)
  have r := rent_le hB _ _ monoA (monoF v hv) v hv (fun u hu huv => up u hu u hu v hv huv)
  unfold typewise
  exact sub_le_sub_right (sub_le_sub_left (mul_le_mul_of_nonneg_left r hα) _) _
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
variable (rank : Set (B × S) → ℕ) (D : B ⊕ S → Set ℝ)
def edgeCap (e : B × S) (θ : Profile B S) (v : ℝ) := D (.inr e.2) ∩ firstBestCap I rank e θ v

theorem bm32_caps_valid (hI : I.IsValid) (hr : IsTieOrder I rank) (e : B × S) (θ : Profile B S) :
    (∀ t, IsCap (D (.inr e.2)) (edgeCap (I := I) rank D e θ t)) ∧
    Monotone (edgeCap (I := I) rank D e θ) := by
  obtain ⟨low,up⟩ := bm32_caps I hI rank hr e θ
  exact ⟨fun t => ⟨inter_subset_left,fun _ hx _ hc h => ⟨hc,low t h hx.2⟩⟩,
    fun _ _ h _ hx => ⟨hx.1,up _ _ h hx.2⟩⟩

private theorem cap_own (e : B × S) (θ : Profile B S) (v : ℝ) :
    (θ.2 e.2 ∈ firstBestCap I rank e θ (θ.1 e.1)) ↔ e ∈ firstBestMatching I rank θ := by
  simp [firstBestCap,updateSeller,updateBuyer]

open Classical in
noncomputable def bm32_X (z : (e : B × S) → Set ℝ → ℝ → ℝ → ℝ) (e : B × S) (θ : Profile B S) : ℝ :=
  if e ∈ I.edges ∧ θ ∈ domainProfiles D then
    z e (edgeCap (I := I) rank D e θ (θ.1 e.1)) (θ.1 e.1) (θ.2 e.2) else 0

theorem bm32_implement (hI : I.IsValid) (hr : IsTieOrder I rank) (hd : ∀ u, (D u).Finite)
    (z : (e : B × S) → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, IsCapCompatible (D (.inl e.1)) (D (.inr e.2)) (z e)) :
    ∃ A : Mechanism I, ∀ e θ, A.x e θ = bm32_X (I := I) rank D z e θ := by
  classical
  apply bm32_realize hI D hd
  · intro e θ hθ; simp [bm32_X,hθ]
  · intro e θ
    unfold bm32_X
    split_ifs with h
    · exact ((hz _ h.1) _ ((bm32_caps_valid rank D hI hr e θ).1 _)).1 _ (h.2.1 _) _ (h.2.2 _)
    · exact ⟨le_rfl,zero_le_one⟩
  · intro θ
    refine ⟨firstBestMatching I rank θ,(bm32_canonical_spec I hI rank _).1,?_⟩
    intro e he
    change 0 < bm32_X (I := I) rank D z e θ at he
    unfold bm32_X at he
    split_ifs at he with h
    · by_contra hn
      have no : θ.2 e.2 ∉ edgeCap (I := I) rank D e θ (θ.1 e.1) :=
        fun hx => hn ((cap_own rank e θ 0).mp hx.2)
      exact (ne_of_gt he) (((hz _ h.1) _ ((bm32_caps_valid rank D hI hr e θ).1 _)).2.1
        _ (h.2.1 _) _ (h.2.2 _) no)
    · exact (lt_irrefl _ he).elim

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
variable (rank : Set (B × S) → ℕ) (D : B ⊕ S → Set ℝ)
private theorem capB (e : B × S) (θ : Profile B S) (r t : ℝ) :
    edgeCap (I := I) rank D e (updateBuyer θ e.1 r) t = edgeCap (I := I) rank D e θ t := by
  simp [edgeCap,firstBestCap,updateBuyer,updateSeller]
private theorem capS (e : B × S) (θ : Profile B S) (r t : ℝ) :
    edgeCap (I := I) rank D e (updateSeller θ e.2 r) t = edgeCap (I := I) rank D e θ t := by
  simp [edgeCap,firstBestCap,updateBuyer,updateSeller]
theorem bm32_domainB {θ : Profile B S} (hθ : θ ∈ domainProfiles D) (i : B) {r : ℝ} (hr : r ∈ D (.inl i)) :
    updateBuyer θ i r ∈ domainProfiles D := by
  classical
  refine ⟨?_,hθ.2⟩
  intro k
  by_cases h : k = i
  · subst k; simpa [updateBuyer] using hr
  · simpa [updateBuyer,Function.update_of_ne h] using hθ.1 k
theorem bm32_domainS {θ : Profile B S} (hθ : θ ∈ domainProfiles D) (j : S) {r : ℝ} (hr : r ∈ D (.inr j)) :
    updateSeller θ j r ∈ domainProfiles D := by
  classical
  refine ⟨hθ.1,?_⟩
  intro k
  by_cases h : k = j
  · subst k; simpa [updateSeller] using hr
  · simpa [updateSeller,Function.update_of_ne h] using hθ.2 k
theorem bm32_own_mono (hI : I.IsValid) (hr : IsTieOrder I rank)
    (z : (e : B × S) → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, IsCapCompatible (D (.inl e.1)) (D (.inr e.2)) (z e))
    (e : B × S) {θ : Profile B S} (hθ : θ ∈ domainProfiles D) :
    MonotoneOn (fun t => bm32_X (I := I) rank D z e (updateBuyer θ e.1 t)) (D (.inl e.1)) ∧
    AntitoneOn (fun t => bm32_X (I := I) rank D z e (updateSeller θ e.2 t)) (D (.inr e.2)) := by
  classical
  by_cases he : e ∈ I.edges
  · obtain ⟨valid,inc⟩ := bm32_caps_valid rank D hI hr e θ
    constructor
    · intro a ha b hb h
      simp only [bm32_X,he,bm32_domainB D hθ e.1 ha,bm32_domainB D hθ e.1 hb,and_self,if_true,capB]
      simpa only [updateBuyer,Function.update_self] using
        (((hz _ he) _ (valid a)).2.2.1 _ (hθ.2 e.2) ha hb h).trans
          (((hz _ he) _ (valid a)).2.2.2.2 _ (valid b) (inc h) _ hb _ (hθ.2 e.2))
    · intro a ha b hb h
      simp only [bm32_X,he,bm32_domainS D hθ e.2 ha,bm32_domainS D hθ e.2 hb,and_self,if_true,capS]
      simpa only [updateSeller,Function.update_self] using
        ((hz _ he) _ (valid (θ.1 e.1))).2.2.2.1 _ (hθ.1 e.1) ha hb h
  · constructor <;> intro a ha b hb h <;> simp [bm32_X,he]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm32_finite_composed (hI : I.IsValid) (rank : Set (B × S) → ℕ) (hr : IsTieOrder I rank)
    (D : B ⊕ S → Set ℝ) (hd : ∀ u, (D u).Finite) (hdom : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D)
    (z : (e : B × S) → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, IsCapCompatible (D (.inl e.1)) (D (.inr e.2)) (z e)) :
    ∃ A : Mechanism I, A.Admissible ∧ A.IsBICOn D ∧ A.IsIIROn D ∧ A.IsNormalizedEnvelope D ∧
      ∀ e θ, A.x e θ = bm32_X (I := I) rank D z e θ := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  obtain ⟨A,hx⟩ := bm32_implement rank D hI hr hd z hz
  let R := bm6_reprice A D hd
  have he : R.IsNormalizedEnvelope D := fun θ hθ =>
    ⟨fun i => if_pos (hθ.1 i),fun j => if_pos (hθ.2 j)⟩
  have hint (f : Profile B S → ℝ) := bm6_int_any (bm6_dom_finite D hd) hdom f
  have hx' (e θ) : R.x e θ = bm32_X (I := I) rank D z e θ := hx e θ
  have hb i : MonotoneOn (R.interimXB i) (D (.inl i)) := by
    intro a ha b hb h
    apply integral_mono_ae (hint _) (hint _)
    filter_upwards [hdom] with θ hθ
    simp only [Mechanism.xB,tsum_fintype,hx']
    exact Finset.sum_le_sum fun j _ => (bm32_own_mono rank D hI hr z hz (i,j) hθ).1 ha hb h
  have hs j : AntitoneOn (R.interimXS j) (D (.inr j)) := by
    intro a ha b hb h
    apply integral_mono_ae (hint _) (hint _)
    filter_upwards [hdom] with θ hθ
    simp only [Mechanism.xS,tsum_fintype,hx']
    exact Finset.sum_le_sum fun i _ => (bm32_own_mono rank D hI hr z hz (i,j) hθ).2 ha hb h
  have hh := bm_normalized_ic_ir hI 0 0 le_rfl D (fun z => Or.inl (hd z)) hdom R he hb hs
  exact ⟨R,bm6_admissible I hI D hd hdom R,hh.1,hh.2,he,hx'⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm32_benchmark_at (I : Market B S) (hI : I.IsValid) (rank : Set (B × S) → ℕ) (θ : Profile B S) :
    (⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.1.1-θ.2 e.1.2)) =
       ∑' e : firstBestMatching I rank θ, ENNReal.ofReal (θ.1 e.1.1-θ.2 e.1.2) := by
  classical
  let w (e : B × S) := θ.1 e.1 - θ.2 e.2
  let M := firstBestMatching I rank θ
  have hM : IsCanonicalMax I rank (fun N => matchingGFT N θ) M := bm32_canonical_spec I hI rank _
  apply le_antisymm _ (le_iSup₂_of_le M hM.1 le_rfl)
  apply iSup₂_le
  intro N hN
  let P := N ∩ {e | 0 < w e}
  have hP := hI.family_downward N hN P inter_subset_left
  have eq (Q : Set (B × S)) : (∑' e : Q, ENNReal.ofReal (w e)) =
      ∑ e ∈ Q.toFinset, ENNReal.ofReal (w e) := by
    rw [tsum_fintype]
    exact (Finset.sum_subtype Q.toFinset (p := fun e => e ∈ Q) (by simp) (fun e => ENNReal.ofReal (w e))).symm
  change (∑' e : N, ENNReal.ofReal (w e)) ≤ ∑' e : M, ENNReal.ofReal (w e)
  have sub : P.toFinset ⊆ N.toFinset := by simpa [P] using (inter_subset_left : P ⊆ N)
  have nn (e) (he : e ∈ P.toFinset) : 0 ≤ w e := (show e ∈ P from Set.mem_toFinset.mp he).2.le
  rw [eq N,eq M,← Finset.sum_subset sub (fun e he hn => ENNReal.ofReal_eq_zero.mpr (by
    by_contra! h; exact hn (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp he,h⟩))),← ENNReal.ofReal_sum_of_nonneg nn]
  calc
    _ ≤ ENNReal.ofReal (matchingGFT M θ) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [matchingGFT,finsum_mem_eq_toFinset_sum] using hM.2.1 P hP
    _ ≤ _ := by
      simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
      change ENNReal.ofReal (∑ e ∈ M.toFinset, w e) ≤ _
      calc
        _ ≤ ENNReal.ofReal (∑ e ∈ M.toFinset, max (w e) 0) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (fun e _ => le_max_left _ _))
        _ = _ := by simp [ENNReal.ofReal_sum_of_nonneg (fun e _ => le_max_right (w e) 0)]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
open Classical in
noncomputable def bm32_selected (I : Market B S) (rank : Set (B × S) → ℕ) (e : B × S) (θ : Profile B S) : ℝ :=
  if e ∈ firstBestMatching I rank θ then max (θ.1 e.1-θ.2 e.2) 0 else 0

theorem bm32_selected_bench (hI : I.IsValid) (rank : Set (B × S) → ℕ)
    (D : B ⊕ S → Set ℝ) (hd : ∀ u, (D u).Finite) (hdom : ∀ᵐ θ ∂typeMeasure I, θ ∈ domainProfiles D) :
    (FB I).toReal = ∑ e : B × S, ∫ θ, bm32_selected I rank e θ ∂typeMeasure I := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have intg (f : Profile B S → ℝ) := bm6_int_any (bm6_dom_finite D hd) hdom f
  have nn (e θ) : 0 ≤ bm32_selected I rank e θ := by unfold bm32_selected; split_ifs <;> positivity
  rw [← integral_finsetSum _ (fun e _ => intg _)]
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun θ => ∑ e, bm32_selected I rank e θ)
       (ae_of_all _ (fun θ => Finset.sum_nonneg (fun e _ => nn e θ))) (intg _).aestronglyMeasurable]
  unfold FB
  congr 1
  apply lintegral_congr
  intro θ
  rw [bm32_benchmark_at I hI rank θ,ENNReal.ofReal_sum_of_nonneg (fun e _ => nn e θ)]
  let M := firstBestMatching I rank θ
  let f (e : B × S) := ENNReal.ofReal (bm32_selected I rank e θ)
  have eq : (∑' e : M, f e.val) = ∑' e, f e :=
    tsum_subtype_eq_of_support_subset fun e he => by
      by_contra hn
      exact he (by simp [f,bm32_selected,show e ∉ firstBestMatching I rank θ from hn])
  simpa only [f,tsum_fintype,bm32_selected,show ∀ e : M, e.val ∈ firstBestMatching I rank θ from fun e => e.property,
    if_true,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using eq
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm32_candidate_from_inputs (hI : I.IsValid)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, IsAuxDomain (I.law u) (D u)) (hd : ∀ u, (D u).Finite)
    (z : B × S → Profile B S → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, ∀ ω ∈ domainProfiles D, IsCapCompatible (D (.inl e.1)) (D (.inr e.2)) (z e ω)) :
    ∃ rank : Set (B × S) → ℕ, IsTieOrder I rank ∧ ∃ ω₀ ∈ domainProfiles D, ∃ A : Mechanism I,
      A.Admissible ∧ A.IsBICOn D ∧ A.IsIIROn D ∧ A.IsNormalizedEnvelope D ∧
      (∀ e θ, A.x e θ = bm32_X (I := I) rank D (fun e => z e ω₀) e θ) ∧
      (FB I).toReal = ∑ e : B × S, ∫ θ, bm32_selected I rank e θ ∂typeMeasure I := by
  classical
  letI : Encodable (Set (B × S)) := Fintype.toEncodable _
  let rank : Set (B × S) → ℕ := Encodable.encode
  have hr : IsTieOrder I rank := Encodable.encode_injective.injOn
  have hdom := bmDomain_ae I hI D (fun u => mem_ae_iff.mpr (hD u).2)
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure;infer_instance
  obtain ⟨ω,hω⟩ := hdom.exists
  obtain ⟨A,ha,hb,hi,he,hx⟩ := bm32_finite_composed hI rank hr D hd hdom (fun e => z e ω)
    (fun e he => hz e he ω hω)
  exact ⟨rank,hr,ω,hω,A,ha,hb,hi,he,hx,bm32_selected_bench hI rank D hd hdom⟩
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}
theorem bm32_pair_resample (hI : I.IsValid) (i : B) (j : S) :
    MeasurePreserving (fun p : ℝ × ℝ × Profile B S => updateSeller (updateBuyer p.2.2 i p.1) j p.2.1)
      ((I.buyerLaw i).prod ((I.sellerLaw j).prod (typeMeasure I))) (typeMeasure I) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have evB : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
  have evS : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
  have b := bm38_resample_marginal _ (fun p => updateBuyer p.2 i p.1) evB
    (by unfold updateBuyer; fun_prop) (bm_resampleB I hI i)
  have s := bm38_resample_marginal _ (fun p => updateSeller p.2 j p.1) evS
    (by unfold updateSeller; fun_prop) (bm_resampleS I hI j)
  exact b.comp ((MeasurePreserving.id _).prod s)

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm32_type_congr {μ : Measure ℝ} {α v : ℝ} {D T : Set ℝ}
    (hD : D.Finite) (hT : T.Finite) (hμ : ∀ᵐ c ∂μ,c∈T) (hv : v∈D) {f g : ℝ → ℝ → ℝ}
    (h : ∀ v∈D,∀ c∈T,f v c=g v c) : typewise α D T μ f v = typewise α D T μ g v := by
  classical
  have he (t) (ht : t∈D) : ∫ c,f t c ∂μ = ∫ c,g t c ∂μ := integral_congr_ae (hμ.mono (h t ht))
  have hb : buyerRent D (fun t => ∫ c,f t c ∂μ) v = buyerRent D (fun t => ∫ c,g t c ∂μ) v := by
    have hE : {d | d∈D ∧ d<v}.Finite := hD.subset fun _ ht => ht.1
    simp only [buyerRent,if_pos hD]
    rw [finsum_mem_eq_finite_toFinset_sum _ hE,finsum_mem_eq_finite_toFinset_sum _ hE]
    apply Finset.sum_congr rfl
    intro t ht
    rw [he t (hE.mem_toFinset.mp ht).1]
  have hs (c) : sellerRent T (f v) c = sellerRent T (g v) c := by
    have hE : {d | d∈T ∧ c<d}.Finite := hT.subset fun _ ht => ht.1
    simp only [sellerRent,if_pos hT]
    rw [finsum_mem_eq_finite_toFinset_sum _ hE,finsum_mem_eq_finite_toFinset_sum _ hE]
    apply Finset.sum_congr rfl
    intro t ht
    rw [h v hv t (hE.mem_toFinset.mp ht).1]
  unfold typewise
  rw [he v hv,hb]
  congr 1
  apply integral_congr_ae
  filter_upwards [hμ] with c hc
  rw [h v hv c hc, hs]

theorem bm32_residual_first {f : Profile B S → ℝ} (hI : I.IsValid) (i : B) (j : S)
    (hi : Integrable f (typeMeasure I)) :
    ∫ θ, f θ ∂typeMeasure I = ∫ θ,∫ v,∫ c,f (updateSeller (updateBuyer θ i v) j c)
       ∂I.sellerLaw j ∂I.buyerLaw i ∂typeMeasure I := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  let μ := typeMeasure I
  let V := I.buyerLaw i
  let C := I.sellerLaw j
  let φ (p : Profile B S × ℝ × ℝ) := updateSeller (updateBuyer p.1 i p.2.1) j p.2.2
  have hp : MeasurePreserving φ (μ.prod (V.prod C)) μ :=
    (bm32_pair_resample hI i j).comp ((measurePreserving_prodAssoc V C μ).comp (Measure.measurePreserving_swap))
  have hφ := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  calc
    _ = ∫ p,f (φ p) ∂μ.prod (V.prod C) := by
      change ∫ θ,f θ ∂μ = _
      conv_lhs => rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    _ = ∫ θ,∫ p,f (φ (θ,p)) ∂V.prod C ∂μ := integral_prod _ hφ
    _ = _ := integral_congr_ae (hφ.prod_right_ae.mono fun θ hθ => integral_prod _ hθ)

theorem bm32_selected_at {α β : ℝ} (ha : 0 ≤ α) (hI : I.IsValid)
    (rank : Set (B × S) → ℕ) (hr : IsTieOrder I rank) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, IsAuxDomain (I.law u) (D u)) (hd : ∀ u,(D u).Finite)
    (z : B × S → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, IsCapCompatible (D (.inl e.1)) (D (.inr e.2)) (z e))
    (hbound : ∀ e ∈ I.edges,∀ K, IsCap (D (.inr e.2)) K → ∀ v∈D (.inl e.1),
        β * ∫ c in K,max (v-c) 0 ∂I.sellerLaw e.2 ≤ typewise α (D (.inl e.1)) (D (.inr e.2)) (I.sellerLaw e.2) (z e K) v)
    (A : Mechanism I) (hA : ∀ e θ,A.x e θ = bm32_X (I:=I) rank D z e θ) (e : B×S) (θ : Profile B S)
    (hθ : θ ∈ domainProfiles D) {v : ℝ} (hv : v∈D (.inl e.1)) :
    β*(∫ c,bm32_selected I rank e (updateSeller (updateBuyer θ e.1 v) e.2 c) ∂I.sellerLaw e.2) ≤
      typewise α (D (.inl e.1)) (D (.inr e.2)) (I.sellerLaw e.2) (bm32Pair A e θ) v := by
  classical
  have : IsProbabilityMeasure (I.sellerLaw e.2) := hI.sellerLaw_prob e.2
  let K := edgeCap (I:=I) rank D e θ
  have hμ : ∀ᵐ c ∂I.sellerLaw e.2,c∈D (.inr e.2) := mem_ae_iff.mpr (hD (.inr e.2)).2
  have hsel : ∫ c,bm32_selected I rank e (updateSeller (updateBuyer θ e.1 v) e.2 c) ∂I.sellerLaw e.2 =
      ∫ c in K v,max (v-c) 0 ∂I.sellerLaw e.2 := by
    have hKm : MeasurableSet (K v) := ((hd (.inr e.2)).subset inter_subset_left).measurableSet
    rw [←integral_indicator hKm]
    apply integral_congr_ae
    filter_upwards [hμ] with c hc
    by_cases h : e∈firstBestMatching I rank (updateSeller (updateBuyer θ e.1 v) e.2 c)
    · have hK : c ∈ K v := ⟨hc,h⟩
      rw [bm32_selected,if_pos h,indicator_of_mem hK]
      simp [updateSeller,updateBuyer]
    · have hK : c ∉ K v := fun h' => h h'.2
      rw [bm32_selected,if_neg h,indicator_of_notMem hK]
  rw [hsel]
  by_cases he : e ∈ I.edges
  · obtain ⟨hc,hm⟩ := bm32_caps_valid rank D hI hr e θ
    have h1 := hbound e he (K v) (hc v) v hv
    have h2 := bm32_cap_correction (μ:=I.sellerLaw e.2) (ν:=I.buyerLaw e.1) (hD (.inl e.1)) (hD (.inr e.2)) (hz e he) K (fun t _ => hc t)
      (hm.monotoneOn _) ha hv
    apply (h1.trans h2).trans_eq
    apply bm32_type_congr (hd _) (hd _) hμ hv
    intro t ht c hc
    have hω := bm32_domainS D (bm32_domainB D hθ e.1 ht) e.2 hc
    unfold bm32Pair
    rw [hA]
    simp only [bm32_X,if_pos (And.intro he hω)]
    simp [K,edgeCap,firstBestCap,updateSeller,updateBuyer]
  · have hem : K v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro c h
      have hM := (bm32_canonical_spec I hI rank (fun M => matchingGFT M (updateSeller (updateBuyer θ e.1 v) e.2 c))).1
      exact he ((hI.family_matching _ hM).1 h.2)
    have hpair : bm32Pair A e θ = fun _ _ => 0 := by
      funext t c
      simp [bm32Pair,hA,bm32_X,he]
    simp [hem,hpair,typewise,buyerRent,sellerRent,hd]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem bm32_finite_bench_bound {α β : ℝ} (ha : 0 ≤ α) (hI : I.IsValid)
    (rank : Set (B × S) → ℕ) (hr : IsTieOrder I rank) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, IsAuxDomain (I.law u) (D u)) (hd : ∀ u,(D u).Finite)
    (z : B × S → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, IsCapCompatible (D (.inl e.1)) (D (.inr e.2)) (z e))
    (hbound : ∀ e ∈ I.edges,∀ K, IsCap (D (.inr e.2)) K → ∀ v∈D (.inl e.1),
        β * ∫ c in K,max (v-c) 0 ∂I.sellerLaw e.2 ≤ typewise α (D (.inl e.1)) (D (.inr e.2)) (I.sellerLaw e.2) (z e K) v)
    (A : Mechanism I) (hA : ∀ e θ,A.x e θ = bm32_X (I:=I) rank D z e θ) :
    β*(FB I).toReal ≤ ∑ e : B×S, ∫ θ,∫ v,
      typewise α (D (.inl e.1)) (D (.inr e.2)) (I.sellerLaw e.2) (bm32Pair A e θ) v
        ∂I.buyerLaw e.1 ∂typeMeasure I := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have hdom := bmDomain_ae I hI D (fun u => mem_ae_iff.mpr (hD u).2)
  have hi := bm6_int_any (bm6_dom_finite D hd) hdom
  rw [bm32_selected_bench hI rank D hd hdom,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hv : ∀ᵐ t ∂I.buyerLaw e.1, t ∈ D (.inl e.1) := mem_ae_iff.mpr (hD (.inl e.1)).2
  have hIv := bm6_int_any (hd (.inl e.1)) hv
  rw [bm32_residual_first hI e.1 e.2 (hi (bm32_selected I rank e)),←integral_const_mul]
  apply integral_mono_ae (hi _) (hi _)
  filter_upwards [hdom] with θ hθ
  rw [←integral_const_mul]
  apply integral_mono_ae (hIv _) (hIv _)
  exact hv.mono (fun v h => bm32_selected_at ha hI rank hr D hD hd z hz hbound A hA e θ hθ h)
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm32_finite_composition (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {B S : Type*} [Fintype B] [Fintype S]
    (I : Market B S) (hI : I.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, IsAuxDomain (Sum.elim I.buyerLaw I.sellerLaw u) (D u))
    (hd : ∀ u, (D u).Finite)
    (z : B × S → Profile B S → Set ℝ → ℝ → ℝ → ℝ)
    (hz : ∀ e ∈ I.edges, ∀ ω ∈ domainProfiles D,
      IsCapCompatible (D (Sum.inl e.1)) (D (Sum.inr e.2)) (z e ω))
    (hbound : ∀ e ∈ I.edges, ∀ ω ∈ domainProfiles D, ∀ κ : Set ℝ, IsCap (D (Sum.inr e.2)) κ →
      ∀ v ∈ D (Sum.inl e.1),
        β * ∫ c in κ, max (v - c) 0 ∂(I.sellerLaw e.2) ≤
          typewise α (D (Sum.inl e.1)) (D (Sum.inr e.2)) (I.sellerLaw e.2) (z e ω κ) v) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ ValphaOn I D α := by
  classical
  obtain ⟨r,hr,ω,hω,A,ha,hbic,hiir,hen,hx,_⟩ := bm32_candidate_from_inputs hI D hD hd z hz
  have hxB := bm32_finite_bench_bound hα hI r hr D hD hd (fun e => z e ω)
    (fun e he => hz e he ω hω) (fun e he => hbound e he ω hω) A hx
  have hLaw : ∀ u, ∀ᵐ t ∂I.law u, t ∈ D u := fun u => mem_ae_iff.mpr (hD u).2
  rw [← bm32_pair_objective hI A ha α D hd hLaw (bmDomain_ae I hI D hLaw) hen] at hxB
  exact (EReal.coe_le_coe_iff.mpr hxB).trans (le_iSup₂_of_le A ⟨ha,hbic,hiir⟩ le_rfl)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm38_regularized_bound_finite (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (𝔖 𝔅 : Set (Measure ℝ))
    (h𝔖 : IsSellerClass α 𝔖) (h𝔅 : IsBuyerClass 𝔅)
    (hbil : ∀ GB ∈ 𝔅, ∀ GS ∈ 𝔖,
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hB : ∀ i, I.buyerLaw i ∈ 𝔅) (hS : ∀ j, I.sellerLaw j ∈ 𝔖)
    (hSfin : ∀ j, IsFiniteSupport (I.sellerLaw j)) :
    let K := regularizedMarket α I
    K.IsValid ∧ Valpha I α = Valpha K α ∧ FB I ≤ FB K ∧
      ∃ D : B ⊕ S → Set ℝ, (∀ u, IsNaturalDomain (K.law u) (D u)) ∧
        ((β * (FB K).toReal : ℝ) : EReal) ≤ ValphaOn K D α := by
  classical
  let K := regularizedMarket α I
  have hb i := (h𝔅 _ (hB i)).1
  have hs j := (h𝔖 _ (hS j)).2.1
  obtain ⟨hr,hval,hfb⟩ := _root_.Proof37.proven α hα I hI hb hs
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
    obtain ⟨z,hz,hv'⟩ := _root_.Proof35.proven α β hα hβ _ _ _ (hweak j) v hv hbil'
    rw [he] at hz hv'
    refine ⟨z,hz,?_⟩
    intro κ hc x hx
    rw [← he] at hx
    obtain ⟨ℓ,rfl⟩ := hx
    exact hv' κ hc ℓ
  choose z hcompat hbound using rules
  have hdf (u) : (D u).Finite := by
    have hf : IsFiniteSupport (K.law u) := by
      cases u with
      | inl i => exact hb i
      | inr j => exact bm38_regularized_finite α (hSfin j) (hK.sellerLaw_prob j)
    rw [bm_buyer_atoms_domain hf (hd u)]
    exact (bm_finite_atoms hf).1
  exact bm32_finite_composition α β hα hβ K hK D (fun u => bm38_natural_aux (hd u)) hdf
    (fun e _ => z e.1 e.2) (fun e _ _ _ => hcompat e.1 e.2)
    (fun e _ _ _ => hbound e.1 e.2)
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
  apply _root_.ProofB6.proven α β hα hβ I hI hfin
  intro GB GS hB hS
  let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
  change FB J < ⊤ → _
  intro hJfin
  have hJ : J.IsValid :=
    ⟨hI.family_matching, hI.family_nonempty, hI.family_downward,
     fun i => (hB i).1, fun j => (hS j).1⟩
  let C : Set (Measure ℝ) := {μ | IsFiniteSupport μ}
  have hBC : IsBuyerClass C := fun _ hF => ⟨hF, fun _ hG _ => hG⟩
  let K := regularizedMarket α J
  obtain ⟨hK,heq,hfb,D,hd,hbound⟩ := bm38_regularized_bound_finite α β hα hβ C C
    (bm_finite_seller_class α) hBC (fun GB hGB GS hGS => hbil GB GS hGB hGS) J hJ hB hS hS
  have hfinK := bm38_fb_finite K hK (fun u => bm38_natural_aux (hd u))
  have hfK (u) : IsFiniteSupport (K.law u) := by
    cases u with
    | inl i => exact hB i
    | inr j => exact bm38_regularized_finite α (hS j) (hK.sellerLaw_prob j)
  rw [heq]
  exact le_trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfinK.ne hfb) hβ))
    (hbound.trans (bm38_finite_whole K hK D hfK hd α hα))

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
    _root_.ProofB9.proven I hI hfin Bn Sn hBm hSm hBx hSx
  apply le_of_tendsto' (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.mul ((ENNReal.tendsto_toReal hfin.ne).comp hlim)))
  intro n
  exact (bm_finite_market α β hα hβ hbil
    (I.restrict (Bn n : Set B) (Sn n : Set S))
    (bm_restrict_valid hI _ _) (lt_of_le_of_lt (hmono.ge_of_tendsto hlim n) hfin)).trans
    ((hlo n).1 α hα)
end
