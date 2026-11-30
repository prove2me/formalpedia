-- Prove2me | solution 1 for SennottDP.BOR.bor_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:40:48.205705+00:00
-- url     : https://prove2.me/submissions/2c6a99ea-a4aa-4def-a744-2ce5b33d966a

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions
import Theorems.hex_f2.hex_16.Thm_SennottDP_SEN_thm_7_2_3_sen_acoi
import Theorems.hex_97.hex_cb.Thm_SennottDP_BOR_sen_of_bor
import Theorems.hex_36.hex_5c.Thm_SennottDP_BOR_optimal_stationary_recurrence
import Theorems.hex_5e.hex_a2.Thm_SennottDP_BOR_acoi_policy_passage
import Theorems.hex_e6.hex_47.Thm_SennottDP_BOR_acoe_at_finite_passage

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}

lemma histProb_eq_disc (θ : SennottDP.Discounted.Policy M) (i : S) : ∀ n s as,
    histProb θ i n s as = SennottDP.Discounted.histProb M θ i n s as := by
  intro n
  induction n with
  | zero => intro s as; rfl
  | succ n ih =>
    intro s as
    simp only [histProb, SennottDP.Discounted.histProb, ih]

lemma expCost_eq_disc (θ : SennottDP.Discounted.Policy M) (i : S) (t : ℕ) :
    expCost θ i t = SennottDP.Discounted.expCost M θ i t := by
  unfold expCost SennottDP.Discounted.expCost stepCost
  simp_rw [histProb_eq_disc]

lemma valueFn_eq_sen (α : ℝ) (i : S) : valueFn M α i = SennottDP.SEN.discValue M α i := by
  unfold valueFn SennottDP.SEN.discValue discCost SennottDP.SEN.discCost
  simp_rw [expCost_eq_disc]

lemma avgCost_eq_sen (θ : SennottDP.Discounted.Policy M) (i : S) :
    avgCost θ i = SennottDP.SEN.avgCost M θ i := by
  unfold avgCost SennottDP.SEN.avgCost horizonCost SennottDP.SEN.horizonCost
  simp_rw [expCost_eq_disc]

lemma avgValue_eq_sen (i : S) : avgValue M i = SennottDP.SEN.avgValue M i := by
  unfold avgValue SennottDP.SEN.avgValue
  simp_rw [avgCost_eq_sen]

lemma relValue_eq_sen (z : S) (α : ℝ) (i : S) : relValue M z α i = SennottDP.SEN.hRel M z α i := by
  unfold relValue SennottDP.SEN.hRel
  simp_rw [valueFn_eq_sen]

lemma senAssumptions_of (z : S) (Mf : S → ℝ) (L : ℝ) (h : SENWith M z Mf L) :
    SennottDP.SEN.SENAssumptions M z Mf L := by
  obtain ⟨⟨B, hB⟩, ⟨hM0, hM⟩, ⟨hL0, hL⟩⟩ := h
  refine ⟨⟨B, fun α hα => ?_⟩, ⟨hM0, fun α hα i => ?_⟩, ⟨hL0, fun α hα i => ?_⟩⟩
  · rw [← valueFn_eq_sen]; exact hB α hα.1 hα.2
  · rw [← relValue_eq_sen]; exact hM α hα.1 hα.2 i
  · rw [← relValue_eq_sen]; exact hL α hα.1 hα.2 i

lemma isLimitFunction_iff (z : S) (h : S → ℝ) :
    IsLimitFunction M z h ↔ SennottDP.SEN.IsLimitFunction M z h := by
  constructor
  · rintro ⟨hV, β, hβ01, hβ1, hβh⟩
    refine ⟨fun α hα => by rw [← valueFn_eq_sen]; exact (hV α hα.1 hα.2).ne, β, id,
      fun n => hβ01 n, hβ1, strictMono_id, fun i => ?_⟩
    simp_rw [← relValue_eq_sen]; exact hβh i
  · rintro ⟨hV, αs, φ, hαs, hαs1, hφ, hh⟩
    refine ⟨fun α h0 h1 => by rw [valueFn_eq_sen]; exact lt_top_iff_ne_top.2 (hV α ⟨h0, h1⟩),
      αs ∘ φ, fun n => hαs (φ n), hαs1.comp hφ.tendsto_atTop, fun i => ?_⟩
    simp_rw [Function.comp, relValue_eq_sen]; exact hh i

/-- A stationary policy in the `BOR` namespace viewed in the `SEN` namespace. -/
def toSEN (e : StationaryPolicy M) : SennottDP.SEN.StationaryPolicy M := ⟨e.1, e.2⟩

lemma realizes_iff (h : S → ℝ) (e : StationaryPolicy M) :
    RealizesMin M h e ↔ SennottDP.SEN.RealizesACOI M h (toSEN e) := Iff.rfl

lemma acoiRHS_eq (h : S → ℝ) (i : S) : acoiRHS M h i = SennottDP.SEN.acoiMin M h i := rfl

lemma exists_realizesMin (h : S → ℝ) : ∃ e : StationaryPolicy M, RealizesMin M h e := by
  have : ∀ i, ∃ a ∈ M.A i, acoiRHS M h i = (M.C i a : EReal) + nextExp M h i a :=
    fun i => Finset.exists_mem_eq_inf' (M.A_nonempty i) _
  choose a ha hmin using this
  exact ⟨⟨a, ha⟩, fun i => (hmin i).symm⟩

theorem bor_main_F {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act) (z : S)
    (d : RandStationaryPolicy M) (ε : ℝ) (hBOR : BORAssumptions M z d ε) :
    ∃ J : ℝ, 0 ≤ J ∧ (∀ i, avgValue M i = ENNReal.ofReal J) ∧
      (∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
        (𝓝 (ENNReal.ofReal J))) ∧
      (SEN M z ∧ (∃ h : S → ℝ, IsLimitFunction M z h) ∧
        ∀ h : S → ℝ, IsLimitFunction M z h → ACOE M J h) ∧
      (∀ e : StationaryPolicy M, IsAvgOptimal e.toPolicy →
        (∃ j ∈ lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε),
          PosRecurrent e.toPolicy j) ∧
        (∀ F : Finset S, (∀ j ∈ F, PosRecurrent e.toPolicy j) →
          (∀ j ∈ F, ∀ k ∈ F, j ≠ k → ¬ Communicate e.toPolicy j k) →
          ((F.card : ℕ) : ℕ∞) ≤ (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).encard) ∧
        (∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j)) ∧
      (∀ h : S → ℝ, IsLimitFunction M z h → ∀ e : StationaryPolicy M, RealizesMin M h e →
        (∀ i, InRStar e.toPolicy i
          (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) ∩
            {j | PosRecurrent e.toPolicy j})) ∧
        ((∀ x y, PosRecurrent e.toPolicy x → PosRecurrent e.toPolicy y →
            Communicate e.toPolicy x y) →
          ∀ x, PosRecurrent e.toPolicy x → IsZStandard e.toPolicy x)) := by
  obtain ⟨Mf, L, hSENW⟩ := sen_of_bor M z d ε hBOR
  have hε : 0 < ε := hBOR.2.1.1
  have hL : 0 ≤ L := hSENW.2.2.1
  have hM2 : SEN2 M z Mf := hSENW.2.1
  obtain ⟨J0, hlim, hexh, hall, -, -⟩ :=
    SennottDP.SEN.thm_7_2_3_sen_acoi M z Mf L (senAssumptions_of z Mf L hSENW)
  set J : ℝ := (J0 : ℝ)
  have hJ0 : 0 ≤ J := J0.2
  have hJe : ENNReal.ofReal J = (J0 : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hJlim : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)) := by
    intro i; simp_rw [valueFn_eq_sen, hJe]; exact hlim i
  -- facts about limit functions
  have hfacts : ∀ h : S → ℝ, IsLimitFunction M z h → (∀ i, -L ≤ h i) ∧
      (∀ i, acoiRHS M h i ≤ ((J + h i : ℝ) : EReal)) ∧
      ∀ e : StationaryPolicy M, RealizesMin M h e →
        IsAvgOptimal e.toPolicy ∧ ∀ i, avgCost e.toPolicy i = ENNReal.ofReal J := by
    intro h hh
    obtain ⟨hb, hacoi, hopt⟩ := hall h ((isLimitFunction_iff z h).1 hh)
    refine ⟨fun i => (hb i).1, fun i => by rw [acoiRHS_eq]; exact hacoi i, fun e he => ?_⟩
    obtain ⟨h1, h2, -⟩ := hopt (toSEN e) ((realizes_iff h e).1 he)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [avgCost_eq_sen, avgValue_eq_sen]; exact h1 i
    · rw [avgCost_eq_sen, hJe]; exact h2 i
  obtain ⟨h0, hh0⟩ := hexh
  have hh0' : IsLimitFunction M z h0 := (isLimitFunction_iff z h0).2 hh0
  obtain ⟨e0, he0⟩ := exists_realizesMin (M := M) h0
  have havg : ∀ i, avgValue M i = ENNReal.ofReal J := by
    intro i
    obtain ⟨hopt, hJ⟩ := (hfacts h0 hh0').2.2 e0 he0
    rw [← hopt i, hJ i]
  have hDe : ∀ e : StationaryPolicy M,
      (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite := by
    intro e
    refine hBOR.2.1.2.subset (fun k hk => ⟨e.1 k, e.2 k, le_trans hk ?_⟩)
    gcongr
    rw [← havg z]
    exact iInf_le _ _
  -- the core: first passages and the ACOE for a minimizer
  have hcore : ∀ h : S → ℝ, IsLimitFunction M z h → ∀ e : StationaryPolicy M, RealizesMin M h e →
      (∀ i, InRStar e.toPolicy i
        (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) ∩ {j | PosRecurrent e.toPolicy j})) ∧
      (∀ i, ((J + h i : ℝ) : EReal) = acoiRHS M h i) ∧
      ((∀ x y, PosRecurrent e.toPolicy x → PosRecurrent e.toPolicy y →
            Communicate e.toPolicy x y) →
          ∀ x, PosRecurrent e.toPolicy x → IsZStandard e.toPolicy x) := by
    intro h hh e he
    obtain ⟨hhL, hacoiR, hopt⟩ := hfacts h hh
    have hacoi_e : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal) :=
      fun k => (he k).symm ▸ hacoiR k
    obtain ⟨heopt, -⟩ := hopt e he
    have hii := optimal_stationary_recurrence M J havg ε hε e heopt (hDe e) z
    have hiii := acoi_policy_passage M h L J ε hL hhL hJ0 hε e hacoi_e (hDe e) hii.2.2
    refine ⟨hiii.1, fun i => ?_, hiii.2⟩
    rw [← he i]
    exact acoe_at_finite_passage M z Mf hM2 L hL J hJ0 hJlim h hh hhL e hacoi_e i _
      ((hDe e).subset Set.inter_subset_left) (hiii.1 i).1
  refine ⟨J, hJ0, havg, hJlim, ⟨⟨Mf, L, hSENW⟩, ⟨h0, hh0'⟩, fun h hh i => ?_⟩,
    fun e he => optimal_stationary_recurrence M J havg ε hε e he (hDe e) z,
    fun h hh e he => ⟨(hcore h hh e he).1, (hcore h hh e he).2.2⟩⟩
  obtain ⟨e, he⟩ := exists_realizesMin (M := M) h
  exact (hcore h hh e he).2.1 i

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act) (z : S)
    (d : RandStationaryPolicy M) (ε : ℝ) (hBOR : BORAssumptions M z d ε) :
    ∃ J : ℝ, 0 ≤ J ∧ (∀ i, avgValue M i = ENNReal.ofReal J) ∧
      (∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
        (𝓝 (ENNReal.ofReal J))) ∧
      -- (i)
      (SEN M z ∧ (∃ h : S → ℝ, IsLimitFunction M z h) ∧
        ∀ h : S → ℝ, IsLimitFunction M z h → ACOE M J h) ∧
      -- (ii)
      (∀ e : StationaryPolicy M, IsAvgOptimal e.toPolicy →
        (∃ j ∈ lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε),
          PosRecurrent e.toPolicy j) ∧
        (∀ F : Finset S, (∀ j ∈ F, PosRecurrent e.toPolicy j) →
          (∀ j ∈ F, ∀ k ∈ F, j ≠ k → ¬ Communicate e.toPolicy j k) →
          ((F.card : ℕ) : ℕ∞) ≤ (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).encard) ∧
        (∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j)) ∧
      -- (iii)
      (∀ h : S → ℝ, IsLimitFunction M z h → ∀ e : StationaryPolicy M, RealizesMin M h e →
        (∀ i, InRStar e.toPolicy i
          (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) ∩
            {j | PosRecurrent e.toPolicy j})) ∧
        ((∀ x y, PosRecurrent e.toPolicy x → PosRecurrent e.toPolicy y →
            Communicate e.toPolicy x y) →
          ∀ x, PosRecurrent e.toPolicy x → IsZStandard e.toPolicy x)) :=
  bor_main_F M z d ε hBOR
