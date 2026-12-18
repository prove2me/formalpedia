-- Prove2me | solution 1 for StationaryBipMatching.online_type_gain_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:07.204599+00:00
-- url     : https://prove2.me/submissions/e74ed1fb-fe06-47da-bc2e-7059060704e2

import Theorems.hex_ad.hex_e3.Thm_StationaryBipMatching_online_reward_tail_bound
import Theorems.hex_c2.hex_d4.Thm_StationaryBipMatching_claim_2_8
import Theorems.hex_47.hex_fd.Thm_StationaryBipMatching_corollary_2_7

open StationaryBipMatching MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

private lemma sample_meas (l : List ℝ) (F : Finset ℕ → ℝ) :
    Measurable fun u => F (pivotalSample l u) := by
  let endF (s : PSState) (u : ℕ → ℝ) := F (match s.pivot with
    | none => s.chosen
    | some (i,a) => if u l.length < a then insert i s.chosen else s.chosen)
  have finish (s) : Measurable (endF s) := by
    unfold endF
    cases hs : s.pivot with
    | none => simpa using (measurable_const (a := F s.chosen) : Measurable (fun _ : ℕ → ℝ => F s.chosen))
    | some z =>
      rcases z with ⟨i,a⟩
      simp only [apply_ite F]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const) measurable_const measurable_const
  have branch (L : List (ℝ × ℕ)) (a b : PSState) (i : ℕ) (t : ℝ)
      (K : PSState → (ℕ → ℝ) → ℝ) (ha : Measurable (K a)) (hb : Measurable (K b)) :
      Measurable (fun u => K (if u i < t then a else b) u) := by
    have e : (fun u => K (if u i < t then a else b) u) =
        fun u => if u i < t then K a u else K b u := by funext u; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const) ha hb
  have fold (L : List (ℝ × ℕ)) (s : PSState) : Measurable fun u : ℕ → ℝ =>
      endF (L.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u := by
    induction L generalizing s with
    | nil => exact finish s
    | cons hd tl ih =>
      let K := fun (s : PSState) (u : ℕ → ℝ) => endF (tl.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) s) u
      change Measurable fun u => K (psStep s hd.2 hd.1 (u hd.2)) u
      unfold psStep
      cases hs : s.pivot with
      | none => exact ih _
      | some z =>
        rcases z with ⟨i,a⟩
        by_cases hv : a+hd.1 ≤ 1 <;> simp only [hv,if_true,if_false] <;> exact branch tl _ _ _ _ K (ih _) (ih _)
  exact fold l.zipIdx ⟨none,∅⟩

private lemma reward_meas {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (j : Fin k) (q : Fin m → ℕ) : Measurable (M.proposalReward p j q) := by
  let L := M.proposalOrder j (countList q)
  let choose := fun S : Finset ℕ => if h : S.Nonempty then L[S.min' h]? else none
  let F := fun S : Finset ℕ => match choose S with
    | some a => M.reward a.2 j | none => 0
  exact sample_meas _ F

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x)
    (j : Fin k) : ENNReal.ofReal ((1 - 1 / Real.exp 1) * M.lpGainSet x {j}) ≤ M.algJ x j := by
  classical
  let c := 1 - 1 / Real.exp 1
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr (Real.one_le_exp (by norm_num)))
  let π := fun q : Fin m → ℕ => ∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i}
  let T := fun q (w : ℝ) => uniformLaw {u | w ≤ M.proposalReward (M.pOn x) j q u}
  have hT (q) : Measurable (T q) := Antitone.measurable (fun _ _ hab => measure_mono fun _ hu => hab.trans hu)
  have hG (q) : M.proposalGain (M.pOn x) j q = ∫⁻ w in Ioi 0, T q w := by
    apply lintegral_eq_lintegral_meas_le
    · apply Filter.Eventually.of_forall; intro u
      unfold Market.proposalReward
      split <;> first | exact M.reward_nonneg _ _ | rfl
    · exact (reward_meas ..).aemeasurable
  let f (i : Fin m) := (Iic (M.reward i j)).indicator (fun _ : ℝ => ENNReal.ofReal (c * x.edge i j))
  have hf (i) : Measurable (f i) := measurable_const.indicator measurableSet_Iic
  have intf (i) : ∫⁻ w in Ioi 0, f i w = ENNReal.ofReal (c * (M.reward i j * x.edge i j)) := by
    rw [show f i = _ from rfl,setLIntegral_indicator measurableSet_Iic,Set.inter_comm,Set.Ioi_inter_Iic,
      setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (mul_nonneg hc (hx.1.1.2.2.1 i j))]
    congr 1; ring
  have hl (w) (hw : 0<w) : ∑ i, f i w ≤ ENNReal.ofReal (M.onRate j) * ∑' q, ENNReal.ofReal (π q) * T q w := by
    rw [show (∑' q, ENNReal.ofReal (π q) * T q w) = _ from claim_2_8 M x hx π (corollary_2_7 M x hx).1 j w hw,
      ← ENNReal.ofReal_mul (M.onRate_pos j).le]
    simp only [f,indicator_apply,mem_Iic,← Finset.sum_filter]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hc (hx.1.1.2.2.1 i j)),← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_left (online_reward_tail_bound M x hx.1 j w) (M.onRate_pos j).le
    dsimp only [c]
    have heq (b : ℝ) : M.onRate j * ((1-1/Real.exp 1) * (b / M.onRate j)) = (1-1/Real.exp 1) * b := by field_simp [(M.onRate_pos j).ne']
    rw [heq] at H
    exact H
  calc
    _ = ∫⁻ w in Ioi 0, ∑ i, f i w := by
      rw [lintegral_finsetSum _ (fun i _ => hf i)]
      simp_rw [intf]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hc (mul_nonneg (M.reward_nonneg i j) (hx.1.1.2.2.1 i j))),← Finset.mul_sum]
      simp [Market.lpGainSet,c]
    _ ≤ ∫⁻ w in Ioi 0, ENNReal.ofReal (M.onRate j) * ∑' q, ENNReal.ofReal (π q) * T q w :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun w hw => hl w hw))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum]
      · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← hG]
        rfl
      · intro q; exact (measurable_const.mul (hT q)).aemeasurable
