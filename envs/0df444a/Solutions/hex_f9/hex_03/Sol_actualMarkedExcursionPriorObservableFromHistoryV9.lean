-- Prove2me | solution 1 for actualMarkedExcursionPriorObservableFromHistoryV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:59:42.120185+00:00
-- url     : https://prove2.me/submissions/568e6993-90e3-4e86-97fc-07e741b7ab3b

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_88.hex_6e.Thm_Kyprianou_Ch06_WorkerC_markedInverseContactAndResidual
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
import Theorems.hex_e5.hex_9b.Thm_configurationAgreementBeforeStrictCrossingV9
import Theorems.hex_06.hex_52.Thm_markedClockCanonicalTriple
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem fallingExtensionPreservesEarlierMaximumContactsV9
    (x : NNReal → ℝ) (T : NNReal)
    (hrc : ∀ q, ContinuousWithinAt x (Ici q) q)
    (hBd : ∀ q, BddAbove (x '' Icc 0 q))
    (hFin : ∀ q, {u | 0 < u ∧ u ≤ q ∧ x u = sSup (x '' Icc 0 u)}.Finite) :
    let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
    let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
    (∀ q, ContinuousWithinAt y (Ici q) q) ∧
    (∀ q, BddAbove (y '' Icc 0 q)) ∧
    (∀ q, S y q = S x (min q T)) ∧
    (∀ q, (S y q).Finite) ∧
    (∀ q, ∀ᶠ u in nhdsWithin q (Ici q), (S y u).ncard = (S y q).ncard) := by
  dsimp only
  let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
  let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
  have hh (q : NNReal) (hq : q ≤ T) : y q = x q := by
    simp [y,min_eq_left hq,tsub_eq_zero_of_le hq]
  have hyBd (q : NNReal) : BddAbove (y '' Icc 0 q) := by
    obtain ⟨b,hb⟩ := hBd q
    refine ⟨b, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    apply le_trans (sub_le_self _ (NNReal.coe_nonneg _))
    exact hb ⟨min u T,⟨zero_le,(min_le_left _ _).trans hu.2⟩,rfl⟩
  have hset (q : NNReal) : S y q = S x (min q T) := by
    ext u
    change (0 < u ∧ u ≤ q ∧ y u = sSup (y '' Icc 0 u)) ↔
      (0 < u ∧ u ≤ min q T ∧ x u = sSup (x '' Icc 0 u))
    by_cases hu : u ≤ T
    · have hsup : y '' Icc 0 u = x '' Icc 0 u := by
        ext r
        constructor <;> rintro ⟨v,hv,rfl⟩
        · exact ⟨v,hv,(hh v (hv.2.trans hu)).symm⟩
        · exact ⟨v,hv,hh v (hv.2.trans hu)⟩
      rw [hh u hu,hsup]
      simp only [le_min_iff,hu,and_true]
    · have hTu := lt_of_not_ge hu
      have he : y u < y T := by
        have hp : (0 : ℝ) < ((u-T : NNReal) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hTu)
        rw [hh T le_rfl,show y u = x T - ((u-T : NNReal) : ℝ) from by simp only [y,min_eq_right hTu.le]]
        exact sub_lt_self _ hp
      have hle : y T ≤ sSup (y '' Icc 0 u) := le_csSup (hyBd u) ⟨T,⟨zero_le,hTu.le⟩,rfl⟩
      simp only [(he.trans_le hle).ne,and_false,le_min_iff,hu,false_and,iff_self]
  have hyFin (q : NNReal) : (S y q).Finite := hset q ▸ hFin (min q T)
  refine ⟨?_,hyBd,hset,hyFin,?_⟩
  · intro q
    have hcont : ContinuousWithinAt (fun v : NNReal => min v T) (Ici q) q :=
      (continuous_id.min continuous_const).continuousWithinAt
    have ht : Tendsto (fun v : NNReal => min v T) (nhdsWithin q (Ici q))
        (nhdsWithin (min q T) (Ici (min q T))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ici q)] with v hv
      change q ≤ v at hv
      exact min_le_min hv le_rfl
    have hcx : ContinuousWithinAt (fun v => x (min v T)) (Ici q) q :=
      (hrc (min q T)).tendsto.comp ht
    have hct : Continuous (fun v : NNReal => ((v-T : NNReal) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_id.sub continuous_const)
    exact hcx.sub hct.continuousWithinAt
  · let C : Set NNReal := {u | y u = sSup (y '' Icc 0 u)}
    have he (q : NNReal) : S y q = C ∩ Ioc 0 q := by
      ext u
      simp [S,C,and_assoc,and_comm,and_left_comm]
    have hLoc := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C
      (fun q => he q ▸ hyFin q) (fun _ => 0)).2.2.2.2
    intro q
    filter_upwards [hLoc q] with u hu
    change (S y u).ncard = (S y q).ncard
    rw [he,he]
    exact hu.1
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem markedCappedPrefixClockMeasurableDecoderV9
    (Q : Measure ((Nat → NNReal) × (NNReal × (NNReal → ℝ)))) [IsFiniteMeasure Q]
    (c : NNReal) :
    ∃ K : (Nat → NNReal) × (NNReal × (NNReal → ℝ)) → NNReal → NNReal, Measurable K ∧
      ∀ᵐ z ∂Q, ∀ (x : NNReal → ℝ),
        (∀ u, z.2.2 u = x (min u z.2.1)) →
        (∀ u, ContinuousWithinAt x (Ici u) u) →
        (∀ u, BddAbove (x '' Icc 0 u)) →
        (∀ u, {v | 0 < v ∧ v ≤ u ∧ x v = sSup (x '' Icc 0 v)}.Finite) →
        ∀ u, K z u =
          if u < z.2.1 then ∑ j ∈ Finset.range
            ({v | 0 < v ∧ v ≤ u ∧ x v = sSup (x '' Icc 0 v)}.ncard+1), z.1 j
          else c+(u-z.2.1) := by
  let Z := (Nat → NNReal) × (NNReal × (NNReal → ℝ))
  let code (z : Z) (i : Sum NNReal Nat) : ℝ :=
    Sum.elim (fun u => z.2.2 u - ((u-z.2.1 : NNReal) : ℝ)) (fun j => z.1 (1+j)) i
  have hc : Measurable code := by
    apply measurable_pi_lambda
    rintro (u|j)
    · exact ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)).sub
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).coe_nnreal_real)
    · exact ((measurable_pi_apply (1+j)).comp measurable_fst).coe_nnreal_real
  let ν := Measure.map code Q
  obtain ⟨O,hO,hGood⟩ := markedClockCanonicalTriple ν
  have hg := ae_of_ae_map hc.aemeasurable hGood
  let K (z : Z) (u : NNReal) := if u < z.2.1 then
      z.1 0 + (O (code z) u).2.2 else c+(u-z.2.1)
  have hK : Measurable K := by
    apply measurable_pi_lambda
    intro u
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
      (((measurable_pi_apply 0).comp measurable_fst).add
        ((measurable_snd.comp measurable_snd).comp ((measurable_pi_apply u).comp (hO.comp hc))))
      (measurable_const.add (measurable_const.sub (measurable_fst.comp measurable_snd)))
  refine ⟨K,hK,?_⟩
  filter_upwards [hg] with z hz
  intro x hx hrc hBd hFin u
  let y (q : NNReal) := x (min q z.2.1) - ((q-z.2.1 : NNReal) : ℝ)
  let S (f : NNReal → ℝ) (q : NNReal) := {v | 0 < v ∧ v ≤ q ∧ f v = sSup (f '' Icc 0 v)}
  have hEq : (fun q => code z (.inl q)) = y := by
    funext q
    change z.2.2 q - _ = x (min q z.2.1) - _
    rw [hx]
  obtain ⟨hRy,hBy,hSy,hFy,hCy⟩ :=
    fallingExtensionPreservesEarlierMaximumContactsV9 x z.2.1 hrc hBd hFin
  change (∀ t, ContinuousWithinAt (fun q => code z (.inl q)) (Ici t) t) → _ at hz
  have hAt (q : NNReal) : code z (.inl q) = y q := congrFun hEq q
  simp only [hEq,hAt] at hz
  have hOeq := hz hRy hBy hFy hCy u
  by_cases h : u < z.2.1
  · change (if u < z.2.1 then z.1 0 + (O (code z) u).2.2 else _) = _
    rw [if_pos h,if_pos h]
    have hh := congrArg (fun a : ℝ × ℝ × NNReal => a.2.2) hOeq
    change (O (code z) u).2.2 =
      ∑ i ∈ Finset.range (S y u).ncard, ((z.1 (1+i) : ℝ)).toNNReal at hh
    have he : S y u = S x (min u z.2.1) := hSy u
    rw [hh,he,min_eq_left h.le]
    simp only [Real.toNNReal_coe]
    change z.1 0 + (∑ j ∈ Finset.range (S x u).ncard, z.1 (1+j)) =
      ∑ j ∈ Finset.range ((S x u).ncard+1), z.1 j
    rw [Finset.sum_range_succ',add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm]
  · simp only [K,if_neg h]
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem frozenCappedPrefixMarksValidV9 {Ω : Type} (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (w : Ω) (T c : NNReal)
    (hcap : ∀ u < T, L u w ≤ c)
    (hMon : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hRt : ∀ u, ContinuousWithinAt (fun v => X v w) (Ici u) u)
    (hLt : ∀ u : NNReal, 0 < u → ∃ y : ℝ, Tendsto (fun v => X v w) (nhdsWithin u (Iio u)) (nhds y))
    (hBd : ∀ u, BddAbove ((fun v => X v w) '' Icc 0 u)) :
    ∀ s z, indexedExcursionDataV2 (stoppedPrefixPathX X T)
      (fun u w => if u < T then L u w else c + (u-T)) s w = some z →
      ValidExcursionMarkV2 z := by
  let Y := stoppedPrefixPathX X T
  let K (u : NNReal) (w : Ω) := if u < T then L u w else c + (u-T)
  have hM : Monotone (fun u => K u w) := by
    intro u v huv
    by_cases hv : v < T
    · simp only [K,if_pos hv,if_pos (huv.trans_lt hv)]
      exact hMon huv
    · by_cases hu : u < T
      · simp only [K,if_neg hv,if_pos hu]
        exact (hcap u hu).trans le_self_add
      · simp only [K,if_neg hv,if_neg hu]
        exact add_le_add_right (tsub_le_tsub_right huv _) c
  have hK (u : NNReal) (hu : u < T) : K u w = L u w := if_pos hu
  have hK' (u : NNReal) (hu : T ≤ u) : K u w = c + (u-T) :=
    if_neg (not_lt_of_ge hu)
  have hY (u : NNReal) (hu : u ≤ T) : Y u w = X u w := by
    simp [Y,stoppedPrefixPathX,min_eq_left hu]
  have hMax (u : NNReal) (hu : u ≤ T) : runningMaximum Y u w = runningMaximum X u w := by
    unfold runningMaximum
    congr 1
    ext a
    constructor <;> rintro ⟨v,hv,rfl⟩
    · exact ⟨v,hv,(hY v (hv.2.trans hu)).symm⟩
    · exact ⟨v,hv,hY v (hv.2.trans hu)⟩
  have hMaxMon (a b : NNReal) (hab : a ≤ b) : runningMaximum X a w ≤ runningMaximum X b w := by
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact le_csSup (hBd b) ⟨u,⟨hu.1,hu.2.trans hab⟩,rfl⟩
  intro s z hz
  let a := excursionInverseClockLeftV2 K s w
  let b := excursionInverseClockV2 K s w
  have hbfin : b ≠ ⊤ := by
    have hle : b ≤ ((T+(s+1) : NNReal) : WithTop NNReal) := by
      apply sInf_le
      refine ⟨T+(s+1),?_,rfl⟩
      change s < K (T+(s+1)) w
      rw [hK' _ le_self_add,add_tsub_cancel_left,← add_assoc]
      exact (show s ≤ c + s by rw [add_comm]; exact le_self_add).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let life := if b = ⊤ then ⊤ else ((b.untopD 0-a.untopD 0 : NNReal) : WithTop NNReal)
  let path (r : NNReal) :=
    if life ≠ ⊤ ∧ life.untopD 0 ≤ r then
      runningMaximum Y (b.untopD 0) w - runningMaximum Y (a.untopD 0) w
    else Y (a.untopD 0+r) w - runningMaximum Y (a.untopD 0) w
  change (if a < b then some (path,life,
    ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life}, ENNReal.ofReal (-path r.1),
    if life = ⊤ then none else some (path (life.untopD 0)).toNNReal) else none) = some z at hz
  by_cases hab : a < b
  · rw [if_pos hab] at hz
    injection hz with he
    subst z
    obtain ⟨bv,hbv⟩ := WithTop.ne_top_iff_exists.mp hbfin
    obtain ⟨av,hav⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    change (bv : WithTop NNReal) = b at hbv
    change (av : WithTop NNReal) = a at hav
    have hab' : av < bv := WithTop.coe_lt_coe.mp (hav ▸ hbv ▸ hab)
    have hbt : bv ≤ T := by
      by_contra! hh
      have h := max_lt_iff.mpr ⟨hab',hh⟩
      obtain ⟨u,hu,hub⟩ := exists_between h
      obtain ⟨v,huv,hvb⟩ := exists_between hub
      have hPlateau (p : NNReal) (hp : av < p) (hq : p < bv) : K p w = s :=
        Bridges.inverseClockPlateauLevelV2 K w s p hM
          (by change a < _; rw [← hav,WithTop.coe_lt_coe]; exact hp)
          (by change _ < b; rw [← hbv,WithTop.coe_lt_coe]; exact hq)
      have htu : T < u := (le_max_right _ _).trans_lt hu
      have htv := htu.trans huv
      have heq := (hPlateau u ((le_max_left _ _).trans_lt hu) hub).trans
        (hPlateau v (((le_max_left _ _).trans_lt hu).trans huv) hvb).symm
      rw [hK' u htu.le,hK' v htv.le,add_left_cancel_iff] at heq
      have heq' := congrArg (fun x : NNReal => x + T) heq
      rw [tsub_add_cancel_of_le htu.le,tsub_add_cancel_of_le htv.le] at heq'
      exact huv.ne heq'
    have hat := hab'.le.trans hbt
    have hLife : life = ((bv-av : NNReal) : WithTop NNReal) := by
      simp only [life,← hav,← hbv,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    have hLiff : life.untopD 0 = bv-av := by rw [hLife,WithTop.untopD_coe]
    have hlfin : life ≠ ⊤ := by rw [hLife]; exact WithTop.coe_ne_top
    have hPQ (q : NNReal) (hq : q < bv-av) : av+q < bv := by
      rw [add_comm]
      exact lt_tsub_iff_right.mp hq
    have hP : path = fun r =>
        if life ≠ ⊤ ∧ life.untopD 0 ≤ r then runningMaximum X bv w - runningMaximum X av w
        else X (av+r) w - runningMaximum X av w := by
      funext q
      unfold path
      rw [← hav,← hbv,WithTop.untopD_coe,WithTop.untopD_coe,hMax _ hat,hMax _ hbt]
      by_cases hq : bv-av ≤ q
      · have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ q := ⟨hlfin,hLiff.symm ▸ hq⟩
        simp only [if_pos hp]
      · simp only [hlfin,hLiff,hq,not_false_eq_true,true_and,if_false,
          hY _ ((hPQ q (lt_of_not_ge hq)).le.trans hbt)]
    obtain ⟨hrc,hleft⟩ := Bridges.shiftedStoppedCadlagV2 (fun u => X u w) av
      (runningMaximum X av w) (runningMaximum X bv w - runningMaximum X av w)
      life hRt hLt
    refine ⟨?_,?_,?_,?_,rfl,?_⟩
    · change 0 < life
      rw [hLife]
      exact WithTop.coe_lt_coe.mpr (tsub_pos_of_lt hab')
    · intro r hr hr2
      change (r : WithTop NNReal) < life at hr2
      rw [hLife,WithTop.coe_lt_coe] at hr2
      have hrb := hPQ r hr2
      have hNo (v : NNReal) (hv : av < v) (hvr : v ≤ av+r) :
          X v w ≠ runningMaximum X v w := by
        obtain ⟨l,hal,hlv⟩ := exists_between hv
        obtain ⟨u,hvu,hub⟩ := exists_between (hvr.trans_lt hrb)
        have hp (p : NNReal) (hp : av < p) (hq : p < bv) : L p w = s := by
          rw [← hK p (hq.trans_le hbt)]
          exact Bridges.inverseClockPlateauLevelV2 K w s p hM
            (by change a < _; rw [← hav,WithTop.coe_lt_coe]; exact hp)
            (by change _ < b; rw [← hbv,WithTop.coe_lt_coe]; exact hq)
        exact Bridges.clockPlateauInteriorNoContactV2 X L w l v u s hlv hvu
          ⟨hp l hal (hlv.trans (hvr.trans_lt hrb)),hp u (hv.trans hvu) hub⟩ hSupp
      have hh := Bridges.noContactStrictBelowBaselineV2 X w av (av+r)
        (lt_add_of_pos_right _ hr) hRt hBd hNo
      change path r < 0
      have hn : ¬ (life ≠ ⊤ ∧ life.untopD 0 ≤ r) := by
        intro h
        exact hr2.not_ge (by simpa only [hLiff] using h.2)
      simp only [hP,if_neg hn]
      exact sub_neg.mpr hh
    · change ∀ r, ContinuousWithinAt path (Ici r) r
      rw [hP]
      exact hrc
    · change ∀ r : NNReal, 0 < r → ∃ y : ℝ, Tendsto path (nhdsWithin r (Iio r)) (nhds y)
      rw [hP]
      exact hleft
    · dsimp only
      rw [if_neg hlfin,if_neg hlfin]
      refine ⟨?_,rfl,?_⟩
      · have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ life.untopD 0 := ⟨hlfin,le_rfl⟩
        simp only [hP,if_pos hp]
        exact sub_nonneg.mpr (hMaxMon av bv hab'.le)
      · intro r hr
        have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ life.untopD 0 := ⟨hlfin,le_rfl⟩
        have hpr : life ≠ ⊤ ∧ life.untopD 0 ≤ r := ⟨hlfin,hr⟩
        simp only [hP,if_pos hp,if_pos hpr]
  · rw [if_neg hab] at hz
    cases hz


open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w)
    (M : Nat → Ω → NNReal) (hM : ∀ j, Measurable (M j))
    (hCount : ∀ᵐ w ∂P, ∀ t, let C := {r | X r w = runningMaximum X r w} ∩ Ioc 0 t
      C.Finite ∧ L t w = ∑ j ∈ Finset.range (C.ncard+1), M j w)
    (n : Nat) (H : Ω → WithTop NNReal) (history : Ω → NNReal × (NNReal → ℝ))
    (hHist : Measurable history)
    (hH : ∀ᵐ w ∂P, H w = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard}))
    (hHis : ∀ᵐ w ∂P, history w =
      ((H w).untopD 0, fun u => X (min u ((H w).untopD 0)) w))
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    ∃ B : Set ((Nat → NNReal) × (NNReal × (NNReal → ℝ))), MeasurableSet B ∧
      ∀ᵐ w ∂P, H w ≠ ⊤ →
        (∑ j ∈ Finset.range n, M j w) ≤ s →
        s < (∑ j ∈ Finset.range (n+1), M j w) →
        (((fun j => if j < n then M j w else (0 : NNReal)),history w) ∈ B ↔
          (preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A) := by
  let Z := (Nat → NNReal) × (NNReal × (NNReal → ℝ))
  let src (w : Ω) : Z := ((fun j => if j < n then M j w else 0),history w)
  have hsrc : Measurable src := by
    apply Measurable.prodMk _ hHist
    apply measurable_pi_lambda
    intro j
    by_cases hj : j < n
    · simpa only [if_pos hj] using hM j
    · simp only [if_neg hj]
      exact measurable_const
  let Q := Measure.map src P
  obtain ⟨K,hKm,hGood⟩ := markedCappedPrefixClockMeasurableDecoderV9 Q (s+1)
  have hg := ae_of_ae_map hsrc.aemeasurable hGood
  let pack (z : Z) (u : NNReal) := (z.2.2 u,(0 : ℝ),K z u)
  have hpack : Measurable pack := by
    apply measurable_pi_lambda
    intro u
    exact ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_const.prodMk ((measurable_pi_apply u).comp hKm))
  let R : Set (NNReal × ExcursionMarkV2) := {a | a.1 ≤ s}
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  let J : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)) :=
    {z | z.2.2.restrict R ∈ A}
  have hr : Measurable (fun m : Measure (NNReal × ExcursionMarkV2) => m.restrict R) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simpa only [Measure.restrict_apply hB, Function.comp_def] using Measure.measurable_coe (hB.inter hR)
  have hJ : MeasurableSet J := (hr.comp (measurable_snd.comp measurable_snd)) hA
  obtain ⟨V,hV,hTrace⟩ := canonicalExcursionTraceTestMeasurableV7 J hJ
  refine ⟨pack ⁻¹' V,hpack hV,?_⟩
  filter_upwards [hg,hH,hHis,hL,hX.2.1,hX.2.2.2.2,hCount] with w hw hHw hh hl hzero hd hc
  intro hf hlo hhi
  let T := (H w).untopD 0
  let C : Set NNReal := {r | X r w = runningMaximum X r w}
  let S (u : NNReal) : Set NNReal := C ∩ Ioc 0 u
  let Y := stoppedPrefixPathX X T
  let J₀ (u : NNReal) (v : Ω) := if u < T then L u v else (s+1)+(u-T)
  have hT : (T : WithTop NNReal) = H w := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hf
    rw [show T = (H w).untopD 0 from rfl,← hv,WithTop.untopD_coe]
  have hsmall (u : NNReal) (hu : u < T) : (S u).ncard < n := by
    by_contra! h
    have ht : H w ≤ (u : WithTop NNReal) := (hHw.trans_le (sInf_le ⟨u,h,rfl⟩))
    exact hu.not_ge (WithTop.coe_le_coe.mp (hT.trans_le ht))
  have hLc (u : NNReal) (hu : u < T) : L u w ≤ s := by
    rw [(hc u).2]
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt (hsmall u hu)))).trans hlo
  have hInv : inverseLocalTime L s w = (T : WithTop NNReal) := by
    rw [hT,hHw]
    exact Kyprianou.Ch06.WorkerC.markedInverseCountThreshold L w
      (fun u => (S u).ncard) (fun j => M j w) (fun u => (hc u).2) s n hlo hhi
  have hCard := (Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual L w C
    (fun u => (hc u).1) (fun j => M j w) (fun u => (hc u).2) s T n hlo hhi hInv).2.1
  have hLcross : s < L T w := by rw [(hc T).2,hCard]; exact hhi
  have hBdd (u : NNReal) : BddAbove ((fun v => X v w) '' Icc 0 u) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hd r).1) (fun r => by
        rcases (hd r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) u
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  have hS (u : NNReal) : {v | 0 < v ∧ v ≤ u ∧ X v w = sSup ((fun r => X r w) '' Icc 0 v)} = S u := by
    ext v
    simp [S,C,runningMaximum,and_assoc,and_left_comm,and_comm]
  have hclock : ∀ u, K (src w) u = J₀ u w := by
    intro u
    have hSrc (r : NNReal) : (src w).2.2 r = X (min r (src w).2.1) w := by
      change (history w).2 r = X (min r (history w).1) w
      rw [hh]
    have hs := hw (fun r => X r w) hSrc
      (fun r => (hd r).1) hBdd (fun r => by rw [hS r]; exact (hc r).1) u
    have ht : (src w).2.1 = T := congrArg Prod.fst hh
    rw [ht,hS] at hs
    rw [hs]
    by_cases hu : u < T
    · rw [if_pos hu,show J₀ u w = L u w from if_pos hu,(hc u).2]
      apply Finset.sum_congr rfl
      intro j hj
      change (if j < n then M j w else 0) = M j w
      exact if_pos ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt (hsmall u hu))
    · rw [if_neg hu]
      exact (if_neg hu).symm
  have hEq : pack (src w) = (fun u => (Y u w,(0:ℝ),J₀ u w)) := by
    funext u
    change ((history w).2 u,(0:ℝ),K (src w) u) = (Y u w,(0:ℝ),J₀ u w)
    rw [hh,hclock]
    rfl
  have hCap (u : NNReal) (hu : u < T) : L u w ≤ s+1 := (hLc u hu).trans le_self_add
  have hMono : Monotone (fun u => J₀ u w) := by
    intro u v huv
    by_cases hv : v < T
    · simp only [J₀,if_pos hv,if_pos (huv.trans_lt hv)]
      exact hl.1 huv
    · by_cases hu : u < T
      · simp only [J₀,if_neg hv,if_pos hu]
        exact (hCap u hu).trans le_self_add
      · simp only [J₀,if_neg hv,if_neg hu]
        exact add_le_add_right (tsub_le_tsub_right huv _) _
  have hYrc (u : NNReal) : ContinuousWithinAt (fun v => Y v w) (Ici u) u := by
    change ContinuousWithinAt (fun v => X (min v T) w) (Ici u) u
    have hcont : ContinuousWithinAt (fun v : NNReal => min v T) (Ici u) u :=
      (continuous_id.min continuous_const).continuousWithinAt
    have ht : Tendsto (fun v : NNReal => min v T) (nhdsWithin u (Ici u))
        (nhdsWithin (min u T) (Ici (min u T))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ici u)] with v hv
      change u ≤ v at hv
      exact min_le_min hv le_rfl
    exact ((hd (min u T)).1).tendsto.comp ht
  have hYB (u : NNReal) : BddAbove ((fun v => Y v w) '' Icc 0 u) := by
    obtain ⟨b,hb⟩ := hBdd u
    refine ⟨b,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hb ⟨min r T,⟨zero_le,(min_le_left r T).trans hr.2⟩,rfl⟩
  have hYvalid := frozenCappedPrefixMarksValidV9 X L w T (s+1) hCap hl.1 hl.2
    (fun u => (hd u).1) (fun u hu => ((hd u).2).resolve_left hu.ne') hBdd
  have hTest := hTrace (fun u => (Y u w,(0:ℝ),J₀ u w)) (by
    refine ⟨?_,hYrc,hYB,hMono,?_⟩
    · simpa [Y,stoppedPrefixPathX] using hzero
    · intro r z hz
      apply hYvalid r z
      exact hz)
  have hSame := configurationAgreementBeforeStrictCrossingV9 X Y L J₀ w s T
    (fun u hu => by simp [Y,stoppedPrefixPathX,min_eq_left hu])
    (fun u hu => if_pos hu) hLcross (by simp [J₀])
  change pack (src w) ∈ V ↔ (preterminalExcursionConfigurationV2 X L w).restrict R ∈ A
  rw [hEq,← hTest,hSame]
  rfl
