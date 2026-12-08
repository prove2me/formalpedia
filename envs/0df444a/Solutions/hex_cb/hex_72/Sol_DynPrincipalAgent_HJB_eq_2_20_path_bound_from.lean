-- Prove2me | solution 1 for DynPrincipalAgent.HJB.eq_2_20_path_bound_from
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:21:17.167977+00:00
-- url     : https://prove2.me/submissions/7246bb1c-d40b-44ae-a92f-ab9b7edacc69

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_35.hex_d7.Thm_DynPrincipalAgent_HJB_lemma_2_5
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_20.hex_15.Thm_DynPrincipalAgent_HJB_lemma_3_4
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing
import Theorems.hex_cb.hex_aa.Thm_DynPrincipalAgent_HJB_exp_bmo_cond_unit_mean
import Theorems.hex_a7.hex_c5.Thm_DynPrincipalAgent_HJB_exp_bmo_mart
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting
import Theorems.hex_73.hex_46.Thm_DynPrincipalAgent_HJB_girsanov_quit_bound_ae
import Theorems.hex_55.hex_6b.Thm_DynPrincipalAgent_HJB_quit_drop_path
import Theorems.hex_27.hex_aa.Thm_DynPrincipalAgent_HJB_drift_exp_bound
import Theorems.hex_47.hex_69.Thm_DynPrincipalAgent_HJB_drift_integrableOn
import Theorems.hex_53.hex_1f.Thm_DynPrincipalAgent_HJB_exp_bmo_unit_mean
import Theorems.hex_48.hex_e1.Thm_DynPrincipalAgent_HJB_girsanov_exp_opt
import Theorems.hex_59.hex_66.Thm_DynPrincipalAgent_HJB_exp_bmo_energy

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace ZeroJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The one-dimensional Brownian motion of a setting, as a `Fin 1`-dimensional standard one. -/
lemma stdBrownian (S : Setting Ω) :
    IsStdBrownian S.P (fun s ω (_ : Fin 1) => S.B s ω) := by
  have := S.isProb
  refine ⟨fun s => measurable_pi_lambda _ fun _ => S.meas s, fun _ => S.brownian, ?_⟩
  exact iIndepFun.of_subsingleton

lemma filt_le (S : Setting Ω) (t : ℝ≥0) (s : ℝ≥0) :
    S.filt t s ≤ brownianFiltration (stdBrownian S) s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) inferInstance) ≤
    (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance)
  have hB : ∀ k ≤ s, Measurable[⨆ j ≤ s, MeasurableSpace.comap
      (fun ω (_ : Fin 1) => S.B j ω) inferInstance] (S.B k) := by
    intro k hk
    have h1 : Measurable[MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B k ω) inferInstance]
        (fun ω (_ : Fin 1) => S.B k ω) := comap_measurable _
    have h2 := (measurable_pi_apply (0 : Fin 1)).comp h1
    exact h2.mono (le_iSup₂_of_le k hk le_rfl) le_rfl
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t ≤ s
  · have : S.shiftB t j = fun ω => S.B (max j t) ω - S.B t ω := rfl
    rw [this]
    exact (hB _ (max_le hj hts)).sub (hB _ hts)
  · have hjt : max j t = t := max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))
    have : S.shiftB t j = fun _ => 0 := by
      funext ω; simp [Setting.shiftB, hjt]
    rw [this]; exact measurable_const

lemma isStronglyProgressive_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) : IsStronglyProgressive 𝓖 u := by
  intro i
  refine (hu i).mono ?_
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h i))

/-- Transfer a simple integrand to a larger filtration. -/
def liftSI {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : SimpleIntegrand 𝓖 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := H.ξ
  meas := fun i => (H.meas i).mono (h _)
  sq := H.sq

lemma isItoIntegral_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) : IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hp, hl⟩, ha, Hs, h1, h2⟩ := hJ
  exact ⟨⟨isStronglyProgressive_mono h hp, hl⟩, fun i => (ha i).mono (h i),
    fun m => liftSI h (Hs m), h1, h2⟩

theorem itoIntegral_zero_ae (S : Setting Ω) (t T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Set.Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = 0 := by
  have := S.isProb
  have hB := stdBrownian S
  have hJ' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) (fun _ _ => 0) J :=
    isItoIntegral_mono (fun s => filt_le S t s) hJ
  have hpt : ∀ u ≤ T, J u =ᵐ[S.P] fun _ => 0 :=
    ito_unique_ae (j := 0) hB hJ' ito_zero (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD : ∀ᵐ ω ∂S.P, ∀ d ∈ D ∩ Set.Iic T, J d ω = 0 := by
    rw [ae_ball_iff (hDc.mono inter_subset_left)]
    intro d hd
    exact hpt d hd.2
  by_cases htT : t ≤ T
  swap
  · exact Filter.Eventually.of_forall fun ω s hts hsT => absurd (le_trans hts hsT) htT
  filter_upwards [hD, hc, hpt t htT] with ω hω hcω htω
  intro s hts hsT
  rcases eq_or_lt_of_le htT with hEq | hlt
  · have : s = t := le_antisymm (hEq ▸ hsT) hts
    rw [this]; exact htω
  · have hEqOn : EqOn (fun s => J s ω) (fun _ => (0:ℝ)) (Icc t T) := by
      refine Set.EqOn.of_subset_closure (s := Ioo t T ∩ D) ?_ hcω continuousOn_const
        (fun d hd => Ioo_subset_Icc_self hd.1) ?_
      · intro d hd
        exact hω d ⟨hd.2, le_of_lt hd.1.2⟩
      · rw [← closure_Ioo (ne_of_lt hlt)]
        calc closure (Ioo t T) ⊆ closure (closure (Ioo t T ∩ D)) :=
              closure_mono (hDd.open_subset_closure_inter isOpen_Ioo)
          _ = closure (Ioo t T ∩ D) := closure_closure
    exact hEqOn ⟨hts, hsT⟩

end ZeroJ
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Cumulative energy `q(s) = ∫₀ˢ |G|²`. -/
noncomputable def qq (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) s, ‖G x.toNNReal ω‖ₑ ^ 2

lemma qq_mono (G : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone (fun s => qq G s ω) := fun _ _ h =>
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

/-- The cumulative energy of a progressive process is progressive. -/
lemma qq_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (i : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Iic i × Ω => qq G p.1 p.2) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  have he : Measurable (fun q : (Iic i × Ω) × ℝ =>
      ((⟨min q.2.toNNReal i, mem_Iic.2 (min_le_right _ _)⟩ : Iic i), q.1.2)) :=
    ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
      (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun q : (Iic i × Ω) × ℝ => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) :=
    (((hG i).comp_measurable he).measurable.enorm).pow_const 2
  set S : Set ((Iic i × Ω) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).coe_nnreal_real))
  have hf := (hg.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun p : Iic i × Ω => qq G p.1 p.2) = fun p => ∫⁻ y : ℝ,
      S.indicator (fun q => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) (p, y) := by
    funext p
    rw [qq, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0:ℝ) ((p.1 : ℝ≥0) : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem (show (p, x) ∈ S from hx)]
      have : x.toNNReal ≤ i :=
        Real.toNNReal_le_iff_le_coe.2 (le_trans hx.2 (by exact_mod_cast p.1.2))
      simp only [min_eq_left this]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (p, x) ∉ S from hx)]
  rw [heq]; exact hf

/-- The quadratic-variation cut `G · 1{q ≤ n}`. -/
noncomputable def cutQ (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if qq G s ω ≤ n then G s ω else 0

lemma cutQ_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (n : ℝ≥0∞) : IsStronglyProgressive 𝓕 (cutQ n G) := by
  intro i
  have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Iic i × Ω | qq G p.1 p.2 ≤ n} := measurableSet_le (qq_prog hG i) measurable_const
  exact StronglyMeasurable.ite hs (hG i) stronglyMeasurable_const

lemma cutQ_abs (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : |cutQ n G s ω| ≤ |G s ω| := by
  simp only [cutQ]; split_ifs <;> simp

lemma cutQ_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (n : ℝ≥0∞) : L2F 𝓕 P T (cutQ n G) := by
  refine ⟨cutQ_prog hG.1 n, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cutQ_abs n G _ ω)) 2

/-- The quadratic variation of the cut process is at most `n`. -/
lemma cutQ_qv (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 ≤ n := by
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  set D : Set ℝ := {x | qq G x.toNNReal ω ≤ n} with hD
  have hDm : MeasurableSet D :=
    measurableSet_le (show Monotone (fun x : ℝ => qq G x.toNNReal ω) from
      fun _ _ h => qq_mono G ω (Real.toNNReal_le_toNNReal h)).measurable measurable_const
  have h1 : ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 = ∫⁻ x in Icc (0:ℝ) T ∩ D, f x := by
    rw [inter_comm, ← setLIntegral_indicator hDm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]; simp only [cutQ, show qq G x.toNNReal ω ≤ n from hx, if_true, hf]
    · rw [indicator_of_notMem hx]
      simp only [cutQ, show ¬ qq G x.toNNReal ω ≤ n from hx, if_false]; simp
  rw [h1]
  set S := Icc (0:ℝ) T ∩ D with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simp
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
  obtain ⟨u, hu, hut, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  set d := sSup S
  have hsub : S ⊆ (⋃ k, Icc (0:ℝ) (u k)) ∪ {d} := by
    intro x hx
    rcases eq_or_lt_of_le (le_csSup hbdd hx) with h | h
    · exact Or.inr h
    · obtain ⟨k, hk⟩ := (hut.eventually (lt_mem_nhds h)).exists
      exact Or.inl (mem_iUnion.2 ⟨k, hx.1.1, le_of_lt hk⟩)
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in (⋃ k, Icc (0:ℝ) (u k)) ∪ {d}, f x := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x) + ∫⁻ x in ({d} : Set ℝ), f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := by
        rw [setLIntegral_measure_zero ({d} : Set ℝ) f (by simp), add_zero]
    _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
        rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
          Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl (hu h))]
        exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
    _ ≤ n := by
        refine iSup_le fun k => ?_
        have hk := (huS k).2
        have h0 : 0 ≤ u k := (huS k).1.1
        simp only [hD, mem_setOf_eq, qq, Real.coe_toNNReal _ h0] at hk
        exact hk

end Cut
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Conv

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi]; simp

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => (G (min p.1.toNNReal s) p.2) ^ 2) :=
    ((hG s).comp_measurable he).pow 2
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) =
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [min_toNNReal hr.2]
  rw [heq]; exact hi

/-- The path `r ↦ G_r(ω)²` is integrable on `[a, T]` when the energy on `[0, T]` is finite. -/
lemma integrableOn_sq {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (ω : Ω)
    (hfin : ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤) :
    IntegrableOn (fun r : ℝ => (G r.toNNReal ω) ^ 2) (Icc a T) := by
  have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
      (prog_joint hG T).measurable).pow_const 2
  refine ⟨h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_)), ?_⟩
  · simp only [min_toNNReal hr.2]
  · have h1 : ∫⁻ r in Icc a T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc ha le_rfl)) hfin
    simpa [HasFiniteIntegral, enorm_pow] using h1

lemma energy_ae_fin {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) : ∀ᵐ ω ∂P, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ := by
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  exact ae_lt_top' hGm.aemeasurable hG.2.ne

/-- Itô isometry for the difference of two Itô integrals, bounded on `[0, u]`. -/
lemma ito_iso_diff_u (S : Setting Ω) {t T : ℝ≥0} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral (S.filt t) S.P T S.B H₁ J₁) (h₂ : IsItoIntegral (S.filt t) S.P T S.B H₂ J₂)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖H₁ r.toNNReal ω - H₂ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have h₁' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₁ J₁ := ZeroJ.isItoIntegral_mono hle h₁
  have h₂' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₂ J₂ := ZeroJ.isItoIntegral_mono hle h₂
  have hd := Peng1990.SMP.ito_add (fun s => S.meas s) h₁' (Peng1990.SMP.ito_smul h₂' (-1))
  have iso := Peng1990.SMP.ito_isometry (j := 0) (j' := 0) hB hd hd hu
  have hm := Peng1990.SMP.ito_memLp (j := 0) hB hd hu
  simp only [if_true] at iso
  have hL : ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, (J₁ u ω + -1 * J₂ u ω) * (J₁ u ω + -1 * J₂ u ω) ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
    ring_nf
  rw [hL, iso]
  refine (ofReal_int_le (Filter.Eventually.of_forall fun ω =>
    setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)).trans
    (lintegral_mono fun ω => ?_)
  refine (ofReal_int_le (Filter.Eventually.of_forall fun r => mul_self_nonneg _)).trans ?_
  refine le_of_eq (lintegral_congr fun r => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  ring_nf

/-- An Itô integral whose integrand vanishes before `t` vanishes at time `t`. -/
lemma ito_eq_zero_at (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    J t =ᵐ[S.P] fun _ => 0 := by
  have hle := ito_iso_diff_u S hJ (ito_zero (W := S.B)) htT
  have hz : ∀ ω, ∫⁻ r in Icc (0:ℝ) t, ‖H r.toNNReal ω - (fun _ _ => (0:ℝ)) r.toNNReal ω‖ₑ ^ 2
      = 0 := by
    intro ω
    rw [← setLIntegral_congr (Ico_ae_eq_Icc (a := (0:ℝ)) (b := (t:ℝ)))]
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => (0:ℝ≥0∞)) fun r hr => ?_]
    · simp
    have : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
    simp [h0 _ this ω]
  simp only [hz, lintegral_zero, nonpos_iff_eq_zero] at hle
  have hJm : Measurable (J t) := ((hJ.2.1 t).mono ((S.filt t).le t)).measurable
  have := (lintegral_eq_zero_iff ((hJm.sub measurable_const).enorm.pow_const 2)).1 hle
  filter_upwards [this] with ω hω
  simpa using hω

/-- `L²` convergence of Itô integrals from dominated almost-everywhere convergence of the
integrands (dominated convergence + Itô isometry). -/
lemma ito_L2_conv (S : Setting Ω) {t T : ℝ≥0} {H : ℕ → ℝ≥0 → Ω → ℝ} {H₀ G : ℝ≥0 → Ω → ℝ}
    {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    (hJ : ∀ N, IsItoIntegral (S.filt t) S.P T S.B (H N) (J N))
    (hJ₀ : IsItoIntegral (S.filt t) S.P T S.B H₀ J₀)
    (hG : L2F (S.filt t) S.P T G)
    (hbd : ∀ N s ω, |H N s ω - H₀ s ω| ≤ |G s ω|)
    (hconv : ∀ ω, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ →
      ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)),
        Tendsto (fun N => H N r.toNNReal ω) atTop (𝓝 (H₀ r.toNNReal ω))) :
    Tendsto (fun N => ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hle : ∀ N, ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂P ≤ e N := fun N =>
    ito_iso_diff_u S (hJ N) hJ₀ le_rfl
  have hpt : ∀ N ω r, ‖H N r ω - H₀ r ω‖ₑ ^ 2 ≤ ‖G r ω‖ₑ ^ 2 := by
    intro N ω r
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hbd N r ω)) 2
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  have hjN : ∀ N, Measurable (fun p : ℝ × Ω =>
      ‖H N (min p.1.toNNReal T) p.2 - H₀ (min p.1.toNNReal T) p.2‖ₑ ^ 2) := fun N =>
    ((prog_joint (hJ N).1.1 T).measurable.sub
      (prog_joint hJ₀.1.1 T).measurable).enorm.pow_const 2
  have hmeasN : ∀ N, Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T,
      ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2) := by
    intro N
    have := (hjN N).lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [min_toNNReal hr.2]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence _ hmeasN
      (fun N => Eventually.of_forall fun ω => lintegral_mono fun r => hpt N ω _) hG.2.ne ?_
    filter_upwards [ae_lt_top' hGm.aemeasurable hG.2.ne] with ω hω
    have h0' : (0 : ℝ≥0∞) = ∫⁻ r in Icc (0:ℝ) T, (0 : ℝ≥0∞) := by simp
    rw [h0']
    refine tendsto_lintegral_of_dominated_convergence' (fun r => ‖G r.toNNReal ω‖ₑ ^ 2) ?_
      (fun N => Eventually.of_forall fun r => hpt N ω _) hω.ne ?_
    · intro N
      have hm := Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
        ‖H N (min r.toNNReal T) w - H₀ (min r.toNNReal T) w‖ₑ ^ 2) (hjN N) (y := ω)
      refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    · filter_upwards [hconv ω hω] with r hr
      have h1 : Tendsto (fun N => H N r.toNNReal ω - H₀ r.toNNReal ω) atTop (𝓝 0) := by
        simpa using hr.sub_const (H₀ r.toNNReal ω)
      have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp (continuous_enorm.tendsto _ |>.comp h1)
      simpa [Function.comp_def] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => bot_le) hle

/-- `L²` convergence gives almost-everywhere convergence along a subsequence. -/
lemma subseq_of_L2 {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N, AEMeasurable (f N) P) (hg : AEMeasurable g P)
    (h : Tendsto (fun N => ∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => f (ns k) ω) atTop (𝓝 (g ω)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae ?_
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hb : ∀ N, P {ω | ε ≤ edist (f N ω) (g ω)} ≤ (∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) / ε ^ 2 := by
    intro N
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (((hf N).sub hg).enorm.pow_const 2) hε2 (ENNReal.pow_ne_top hεt))
    simp only [mem_setOf_eq, edist_eq_enorm_sub] at hω ⊢
    exact pow_le_pow_left₀ bot_le hω 2
  have h' := ENNReal.Tendsto.div_const h (Or.inr hε2)
  rw [ENNReal.zero_div] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le) hb

/-- The cumulative energy is left-continuous: if it exceeds `n` at `r > 0`, it already exceeds
`n` strictly before `r`. -/
lemma qq_left (G : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r) {n : ℝ≥0∞}
    (h : n < Cut.qq G r ω) : ∃ s < r, n < Cut.qq G s ω := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto' hr
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  have hsub : Ico (0:ℝ) r ⊆ ⋃ k, Icc (0:ℝ) (u k) := by
    intro x hx
    have hx' : x.toNNReal < r := (Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2
    obtain ⟨k, hk⟩ := (hu2.eventually (lt_mem_nhds hx')).exists
    refine mem_iUnion.2 ⟨k, hx.1, ?_⟩
    have := (Real.toNNReal_lt_iff_lt_coe hx.1).1 hk
    exact this.le
  have hq : Cut.qq G r ω ≤ ⨆ k, Cut.qq G (u k) ω := by
    calc Cut.qq G r ω = ∫⁻ x in Ico (0:ℝ) r, f x := by
          rw [Cut.qq]; exact (setLIntegral_congr Ico_ae_eq_Icc).symm
      _ ≤ ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := lintegral_mono_set hsub
      _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
          rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
            Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl
              (by exact_mod_cast hu.monotone h))]
          exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
      _ = ⨆ k, Cut.qq G (u k) ω := rfl
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 (lt_of_lt_of_le h hq)
  exact ⟨u k, (hu1 k).2, hk⟩

end Conv
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace R35

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Lbar_le_zero (hM : M.A22) (θ : Θ) {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ M.T) : M.Lbar θ a ≤ 0 := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT]
  refine setIntegral_nonpos measurableSet_Ioc fun r hr => ?_
  have := hM.f_le θ r ⟨ha.trans hr.1.le, hr.2⟩ M.C₀ le_rfl
  have hp : 0 < 1 / M.Λ₀ := by have := L34.Λ₀_pos M hM; positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma Lund_ge (h31 : M.A31) (θ : Θ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) M.T) : -2 * M.Λ₀ ≤ M.Lund θ a := by
  have h1 := (h31.a27.R_bounds θ a ha).1
  have h2 := (abs_le.1 (h31.c_bdd θ a ha)).2
  unfold Model.Lund; linarith

lemma Lbar_eq_set (θ : Θ) {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- Remark 3.5 (deterministic part): for `δ > 0` one index `n` and one bound `K` serve every
restart `(τ, X)` with `τ ≤ T − δ` and `L̲^θ_τ ≤ X ≤ L̄^θ_τ`. -/
theorem uniform (hM : M.A22) (h31 : M.A31) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ K : ℝ, 0 < n ∧ ∀ (θ : Θ) (τ : ℝ≥0) (X : ℝ), (τ : ℝ) ≤ M.T - δ →
      M.Lund θ τ ≤ X → X ≤ M.Lbar θ τ →
      (τ : ℝ) + (M.Lbar θ τ - X) / n < M.T ∧
      (∀ s : ℝ, (τ : ℝ) ≤ s → s ≤ M.T → -K ≤ M.eta36 θ τ X n s ∧ M.eta36 θ τ X n s ≤ M.C₀) ∧
      ∫ s in Icc (τ : ℝ) M.T, M.f θ s (M.eta36 θ τ X n s) = X := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M.Λ₀ / δ)
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, |M.C₀| + Real.sqrt (2 * M.Λ₀ * n), Nat.cast_pos.1 hn0, ?_⟩
  intro θ τ X hτ hX1 hX2
  have hτ0 : (τ : ℝ) ∈ Icc (0:ℝ) M.T := ⟨τ.2, by linarith⟩
  have hgap : M.Lbar θ τ - X ≤ 2 * M.Λ₀ := by
    have := Lbar_le_zero M hM θ hτ0.1 hτ0.2
    have := Lund_ge M h31 θ hτ0
    linarith
  have hε : (M.Lbar θ τ - X) / n < δ := by
    rw [div_lt_iff₀ hn0]
    have : 2 * M.Λ₀ < δ * n := by
      have h' := hn; rw [div_lt_iff₀ hδ] at h'; linarith
    linarith
  have hεT : (τ : ℝ) + L34.eps M θ τ X n ≤ M.T := by unfold L34.eps; linarith
  refine ⟨by linarith, fun s h1 h2 => ⟨?_, L34.eta_le M θ τ X n hM hεT h1 h2⟩, ?_⟩
  · have := L34.eta_ge M θ τ X n hM hεT h1 h2
    have := neg_abs_le M.C₀
    linarith
  · rw [L34.int_f_eta M θ τ X n hM hX2 hεT hτ0.2 le_rfl, min_eq_right hεT,
      ← Lbar_eq_set M θ hτ0.2]
    unfold L34.eps
    field_simp
    ring
end R35
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36

lemma amgm {l a : ℝ} (hl : 0 < l) : a ≤ (l * a ^ 2 + 1 / l) / 2 := by
  have key : l * ((l * a ^ 2 + 1 / l) / 2) = ((l * a) ^ 2 + 1) / 2 := by field_simp
  have h2 : l * a ≤ l * ((l * a ^ 2 + 1 / l) / 2) := by
    rw [key]; nlinarith [sq_nonneg (l * a - 1)]
  exact le_of_mul_le_mul_left h2 hl

lemma pt {l Λ K C0 z e ih : ℝ} (hl : 0 < l) (hΛ : 0 ≤ Λ) (hK1 : 1 ≤ K) (hKΛ : Λ ^ 2 ≤ K)
    (hih : |ih| ≤ Λ * |z|) (he : e ≤ C0) :
    |ih - e| ≤ (l * K / 2) * ((z ^ 2 + C0 - e) + e ^ 2) + 1 / l := by
  have h1 := amgm (a := Λ * |z|) hl
  have h2 := amgm (a := |e|) hl
  have h3 : |ih - e| ≤ Λ * |z| + |e| := (abs_sub _ _).trans (by linarith)
  have hz : (Λ * |z|) ^ 2 = Λ ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
  have he2 : |e| ^ 2 = e ^ 2 := sq_abs e
  rw [hz] at h1; rw [he2] at h2
  have h4 : Λ ^ 2 * z ^ 2 + e ^ 2 ≤ K * ((z ^ 2 + C0 - e) + e ^ 2) := by
    have := sq_nonneg z; have := sq_nonneg e
    nlinarith
  have h5 : l * (Λ ^ 2 * z ^ 2 + e ^ 2) ≤ l * (K * ((z ^ 2 + C0 - e) + e ^ 2)) :=
    mul_le_mul_of_nonneg_left h4 hl.le
  nlinarith

theorem reward_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) *
              (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) := by
  obtain ⟨C2, hC2, h25⟩ := lemma_2_5 T C₀ Λ₀
  set K : ℝ := max (Λ₀ ^ 2) 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  refine ⟨Real.sqrt (2 * K * C2), by positivity, ?_⟩
  intro Θ _ M hT hC hΛ hM Ω _ S θ t x ht hx η Z hA I hI
  obtain ⟨h1, h2⟩ := h25 M hT hC hΛ hM S θ t x ht hx η Z hA I hI
  have hA' := hA
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, _⟩, _⟩ := hA'
  have hΛp := L34.Λ₀_pos M hM
  have hKΛ : M.Λ₀ ^ 2 ≤ K := by rw [hΛ]; exact le_max_left _ _
  -- the Girsanov measure is a probability measure
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t M.T ht.le Z _ J I K' hZK hαZ hJ hI).1
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I with hQ
  -- constants
  have ht' : (t : ℝ) < M.T := by exact_mod_cast ht
  have hLbar0 := R35.Lbar_le_zero M hM θ (NNReal.coe_nonneg t) ht'.le
  set b : ℝ := (M.T : ℝ) - t with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set Sm : ℝ := M.Lbar θ t - x + ((M.T : ℝ) - t - x) with hSm
  have hS0 : 0 < Sm := by rw [hSm]; linarith
  set u : ℝ := K * C2 * Sm with hu
  have hu0 : 0 < u := by positivity
  set l : ℝ := Real.sqrt (2 * b / u) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * b / u := Real.sq_sqrt (by positivity)
  set c : ℝ := l * K / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- measurability
  have hj1 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal
      ((Z (min p.1.toNNReal M.T) p.2) ^ 2 + M.C₀ - η (min p.1.toNNReal M.T) p.2)) :=
    ENNReal.measurable_ofReal.comp ((((Conv.prog_joint hZp M.T).measurable.pow_const 2).add_const _).sub
      (Conv.prog_joint hηp M.T).measurable)
  have hj2 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal ((η (min p.1.toNNReal M.T) p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((Conv.prog_joint hηp M.T).measurable.pow_const 2)
  set F1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T,
    ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) with hF1
  set F2 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T,
    ENNReal.ofReal ((η r.toNNReal ω) ^ 2) with hF2
  have hF1m : Measurable F1 := by
    have := hj1.lintegral_prod_left' (μ := volume.restrict (Icc (t : ℝ) M.T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [Conv.min_toNNReal hr.2]
  -- pointwise bound
  have hpt : ∀ ω, ∀ r ∈ Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
        ENNReal.ofReal c * (ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
          + ENNReal.ofReal ((η r.toNNReal ω) ^ 2)) + ENNReal.ofReal (1 / l) := by
    intro ω r hr
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0.1).2 hr.1
    have hrT : r.toNNReal ≤ M.T := by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hηr := (hηb r.toNNReal htr hrT ω).2
    have hp := pt (l := l) (K := K) (C0 := M.C₀) hl0 hΛp.le hK1 hKΛ
      (L25.Ih_bound M θ hM hr0 (Z r.toNNReal ω)) hηr
    have hq1 : 0 ≤ (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω := by nlinarith [sq_nonneg (Z r.toNNReal ω)]
    rw [← ENNReal.ofReal_add hq1 (sq_nonneg _), ← ENNReal.ofReal_mul hc0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hp
  -- integrate in time
  have hinner : ∀ ω, ∫⁻ r in Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
        ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
    intro ω
    have hae1 : AEMeasurable (fun r : ℝ => ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω))
        (volume.restrict (Icc (t : ℝ) M.T)) := by
      refine (hj1.comp (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable.congr
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_))
      simp only [Function.comp, id, Conv.min_toNNReal hr.2]
    calc ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
        ≤ ∫⁻ r in Icc (t : ℝ) M.T, (ENNReal.ofReal c *
            (ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
              + ENNReal.ofReal ((η r.toNNReal ω) ^ 2)) + ENNReal.ofReal (1 / l)) :=
          setLIntegral_mono' measurableSet_Icc (hpt ω)
      _ = ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' hae1, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Icc]
  -- integrate in ω
  calc ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ∂volume ∂Q
      ≤ ∫⁻ ω, (ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b) ∂Q :=
        lintegral_mono hinner
    _ = ENNReal.ofReal c * (∫⁻ ω, F1 ω ∂Q + ∫⁻ ω, F2 ω ∂Q)
          + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hF1m, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (C2 * (M.Lbar θ t - x))
          + ENNReal.ofReal (C2 * ((M.T : ℝ) - t - x)))
          + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
        gcongr
    _ = ENNReal.ofReal (c * (C2 * Sm) + 1 / l * b) := by
        have hA0 : 0 ≤ C2 * (M.Lbar θ t - x) := by have := sub_nonneg.2 hx; positivity
        have hB0 : 0 ≤ C2 * ((M.T : ℝ) - t - x) := by
          apply mul_nonneg hC2.le; linarith
        rw [← ENNReal.ofReal_add hA0 hB0, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [hSm]; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        -- c * C2 * Sm = l * u / 2 and b / l = l * u / 2
        have e1 : c * (C2 * Sm) = l * u / 2 := by rw [hc, hu]; ring
        have e2 : 1 / l * b = l * u / 2 := by
          field_simp
          have : l ^ 2 * u = 2 * b := by rw [hl2]; field_simp
          nlinarith [this]
        rw [e1, e2]
        have hsq : Real.sqrt (2 * K * C2) * Real.sqrt (b * Sm) = Real.sqrt (2 * b * u) := by
          rw [← Real.sqrt_mul (by positivity), hu]; congr 1; ring
        rw [hsq]
        have hlu : l * u = Real.sqrt (2 * b * u) := by
          rw [hl, show 2 * b * u = (2 * b / u) * u ^ 2 by field_simp]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
        linarith
end Q36
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `λ (f + H) ≤ ½ α² − ½ (α − λ z)²` with `α = I^h(z)`, `λ = Λ₀⁻³`. -/
lemma drift_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) (z : ℝ) :
    (1 / M.Λ₀ ^ 3) * (M.f θ s η + M.H θ s z) ≤
      (1 / 2) * (M.Ih θ s z) ^ 2 - (1 / 2) * (M.Ih θ s z - (1 / M.Λ₀ ^ 3) * z) ^ 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hz := L25.z_sq_le M θ hM hs z
  have hf := hM.f_le θ s hs η hη
  have hf0 : M.f θ s η ≤ 0 := hf.trans (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  unfold Model.H
  set a := M.Ih θ s z
  set l : ℝ := 1 / M.Λ₀ ^ 3 with hl
  have hl0 : 0 < l := by positivity
  have h1 : l * z ^ 2 ≤ 2 * M.h θ s a := by
    rw [hl, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0.le, mul_nonpos_of_nonneg_of_nonpos hl0.le hf0]

/-- (2.12): `0 ≤ H(θ; s, z) ≤ Λ₀ z² / 2`. -/
lemma H_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    0 ≤ M.H θ s z ∧ M.H θ s z ≤ M.Λ₀ * z ^ 2 / 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hza := L25.dh_Ih M θ hM hs z
  have hlow := L25.h_lower M θ hM hs (M.Ih θ s z)
  have hmono := L34.dh_strictMono M hM θ hs
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have h0 := hM.h_zero θ s hs
  unfold Model.H
  set a := M.Ih θ s z with ha
  constructor
  · -- `h(a) ≤ a h'(a) = a z` by the mean value theorem and monotonicity of `h'`
    rcases lt_trichotomy 0 a with hpos | hzero | hneg
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hpos hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hcd
      have : deriv (M.h θ s) c ≤ z := hza ▸ hmono.monotone hc.2.le
      nlinarith
    · rw [← hzero, h0]; simp
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hneg hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, zero_sub, zero_sub, eq_div_iff (by linarith)] at hcd
      have : z ≤ deriv (M.h θ s) c := hza ▸ hmono.monotone hc.1.le
      nlinarith
  · rw [div_le_iff₀ (by positivity)] at hlow
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (a - M.Λ₀ * z)]

end Q61e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61h

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Clamping a time into `[0, T]`. -/
def clampT (r : ℝ) : ℝ := max 0 (min r M.T)

lemma clampT_mem (r : ℝ) : clampT M r ∈ Icc (0:ℝ) M.T :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

lemma clampT_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : clampT M r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

lemma measurable_clampT : Measurable (clampT M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `(s, z) ↦ I^h(θ; s, z)` is jointly measurable on `[0, T] × ℝ` (after clamping the time). -/
lemma Ih_meas (hM : M.A22) : Measurable (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) := by
  refine measurable_of_Iio fun x => ?_
  have hset : (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) ⁻¹' Iio x =
      {p : ℝ × ℝ | p.2 < deriv (M.h θ (clampT M p.1)) x} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_setOf_eq]
    have hs := clampT_mem M p.1
    have hmono := L34.dh_strictMono M hM θ hs
    rw [← hmono.lt_iff_lt, L25.dh_Ih M θ hM hs]
  rw [hset]
  have hdh : Measurable (fun p : ℝ × ℝ => deriv (M.h θ (clampT M p.1)) x) :=
    hM.dh_meas.comp (measurable_const.prodMk (((measurable_clampT M).comp measurable_fst).prodMk
      measurable_const))
  exact measurableSet_lt measurable_snd hdh

/-- The drift `r ↦ f(θ; r, η_r) + H(θ; r, Z_r)` of a fixed type is integrable on `[a, b] ⊆ [0, T]`
when `η` is bounded and `Z` is square integrable there. -/
lemma drift_int (hM : M.A22) {Ω : Type} (η Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {a b : ℝ≥0} (hb : b ≤ M.T)
    (K : ℝ) (hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω)
    (hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω)
    (hηb : ∀ s : ℝ≥0, a ≤ s → s ≤ b → -K ≤ η s ω ∧ η s ω ≤ M.C₀)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (a : ℝ) b)) :
    IntegrableOn (M.drift θ η Z ω) (Icc (a : ℝ) b) := by
  have hΛ := L34.Λ₀_pos M hM
  -- a measurable function agreeing with the drift on `[a, b]`
  set e : ℝ → ℝ := fun r => η (min r.toNNReal M.T) ω with he
  set z : ℝ → ℝ := fun r => Z (min r.toNNReal M.T) ω with hz
  set φ : ℝ → ℝ := fun r => M.f θ (clampT M r) (e r) +
    (z r * M.Ih θ (clampT M r) (z r) - M.h θ (clampT M r) (M.Ih θ (clampT M r) (z r))) with hφ
  have hφm : Measurable φ := by
    have hc := measurable_clampT M
    have hI : Measurable (fun r => M.Ih θ (clampT M r) (z r)) :=
      (Ih_meas M θ hM).comp (measurable_id.prodMk hZm)
    refine (hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηm))).add
      ((hZm.mul hI).sub (hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))))
  have hab : ∀ r ∈ Icc (a : ℝ) b, r ∈ Icc (0:ℝ) M.T := fun r hr =>
    ⟨(NNReal.coe_nonneg a).trans hr.1, hr.2.trans (by exact_mod_cast hb)⟩
  have hmin : ∀ r ∈ Icc (a : ℝ) b, min r.toNNReal M.T = r.toNNReal := fun r hr =>
    min_eq_left (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hab r hr).1]; exact (hab r hr).2)
  have heq : EqOn (M.drift θ η Z ω) φ (Icc (a : ℝ) b) := by
    intro r hr
    simp only [Model.drift, Model.H, hφ, he, hz, hmin r hr, clampT_eq M (hab r hr)]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc
  -- domination
  set C : ℝ := |M.f θ 0 (-K)| + M.ρ M.T with hC
  refine Integrable.mono' ((integrableOn_const (C := C) (by simp)).add (hZ2.const_mul (M.Λ₀ / 2)))
    hφm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 := hab r hr
  rw [← heq hr]
  have hrnn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0.1
  have hηr := hηb r.toNNReal (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.1)
    (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.2)
  have hH := Q61e.H_bounds M θ hM hr0 (Z r.toNNReal ω)
  have hf := hM.f_le θ r hr0 _ hηr.2
  have hfmono : M.f θ r (-K) ≤ M.f θ r (η r.toNNReal ω) :=
    (L34.f_strictMonoOn M hM θ hr0).monotoneOn (hηr.1.trans hηr.2) hηr.2 hηr.1
  have hfu := hM.f_unif θ r hr0 0 ⟨le_rfl, by positivity⟩ (-K) (hηr.1.trans hηr.2)
  have hρ : M.ρ |r - 0| ≤ M.ρ M.T := by
    rw [sub_zero, abs_of_nonneg hr0.1]
    exact hM.modulus.mono hr0.1 (by positivity : (0:ℝ) ≤ M.T) hr0.2
  have hf0 : M.f θ r (η r.toNNReal ω) ≤ 0 := hf.trans (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))
  simp only [Model.drift, Pi.add_apply, Real.norm_eq_abs]
  have h1 := (abs_le.1 hfu).1
  have h2 : |M.f θ 0 (-K)| ≥ -M.f θ 0 (-K) := neg_le_abs _
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2]

end Q61h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q218

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The time-clamped effort `α'_r = I^h(θ; r ∧ T, Z_r)` started at `t` is progressive. -/
lemma alphac_prog (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : IsStronglyProgressive (S.filt t) Z) :
    IsStronglyProgressive (S.filt t)
      (startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω))) := by
  classical
  intro s
  have heq : (fun p : Set.Iic s × Ω =>
      startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω)) p.1 p.2) =
      fun p => if p ∈ {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} then
        M.Ih θ (Q61h.clampT M ((p.1 : ℝ≥0) : ℝ)) (Z p.1 p.2) else 0 := by
    funext p; by_cases hp : t ≤ (p.1 : ℝ≥0) <;> simp [startAt, hp]
  rw [heq]
  letI : MeasurableSpace Ω := S.filt t s
  have hcoe : Measurable (fun p : Set.Iic s × Ω => ((p.1 : ℝ≥0) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real
  have hc : MeasurableSet {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  refine (Measurable.ite hc ?_ measurable_const).stronglyMeasurable
  exact (Q61h.Ih_meas M θ hM).comp (hcoe.prodMk (hZ s).measurable)

lemma alphac_bound (hM : M.A22) (r z : ℝ) :
    |M.Ih θ (Q61h.clampT M r) z| ≤ M.Λ₀ * |z| :=
  L25.Ih_bound M θ hM (Q61h.clampT_mem M r) z

lemma Lbar_eq_set {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- (2.18), "only if": an admissible contract for `(t, x)` forces `x ≤ L̄^θ_t`. -/
theorem le_Lbar (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (x : ℝ) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t x η Z) :
    x ≤ M.Lbar θ t := by
  classical
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, hJc⟩, hfin⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  set α' : ℝ≥0 → Ω → ℝ := fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω) with hα'
  have hαp := alphac_prog M θ hM S t Z hZp
  -- square integrability of the clamped effort
  have hpt : ∀ r ω, ‖startAt t α' r ω‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) * ‖startAt t Z r ω‖ₑ ^ 2 := by
    intro r ω
    by_cases hr : t ≤ r
    · simp only [startAt, if_pos hr, hα', Real.enorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_pow hΛ.le, ← mul_pow, ← ENNReal.ofReal_mul hΛ.le]
      gcongr
      exact alphac_bound M θ hM _ _
    · simp [startAt, hr]
  have hL2 : L2F (S.filt t) S.P M.T (startAt t α') := by
    refine ⟨hαp, ?_⟩
    have hb : ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P ≤
        ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
      calc ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
          ≤ ∫⁻ ω, ENNReal.ofReal (M.Λ₀ ^ 2) *
              ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
            refine lintegral_mono fun ω => ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun r => hpt _ _
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ.1.2)
  obtain ⟨I, hI⟩ := ito_exists_filt S t M.T (startAt t α') hL2
    (fun s hs ω => by simp [startAt, not_le.2 hs])
  set K : ℝ := max (max Kz 0) M.Λ₀ with hK
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α' r ω| ≤ K * |Z r ω| := fun r _ _ ω =>
    (alphac_bound M θ hM _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  obtain ⟨hQprob, hMint, hM0⟩ := girsanov_bmo_mean_zero S t M.T ht.le Z α' J I K hZK hαZ hJ hI
  -- the pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, x + (J M.T ω - J t ω -
      ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω) ≤ M.Lbar θ t := by
    filter_upwards [hfin, Conv.energy_ae_fin hJ.1] with ω ⟨hint, hfwd⟩ hE
    have hmem : ∀ r ∈ Icc (t : ℝ) M.T, r ∈ Icc (0:ℝ) M.T := fun r hr =>
      ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : ∀ r ∈ Icc (t : ℝ) M.T, t ≤ r.toNNReal := fun r hr => by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hr.1
    have hrT : ∀ r ∈ Icc (t : ℝ) M.T, r.toNNReal ≤ M.T := fun r hr => by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) :=
      (Conv.integrableOn_sq hJ.1.1 M.T (NNReal.coe_nonneg t) ω hE).congr_fun
        (fun r hr => by simp only [startAt, if_pos (htr r hr)]) measurableSet_Icc
    -- measurable versions of the paths
    have hzm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => Z (min r.toNNReal M.T) ω)
        (Conv.prog_joint hZp M.T).measurable
    have hprod : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M ((min r.toNNReal M.T : ℝ≥0) : ℝ)) (Z (min r.toNNReal M.T) ω) :=
      hzm.mul ((Q61h.Ih_meas M θ hM).comp
        (((measurable_real_toNNReal.min measurable_const).coe_nnreal_real).prodMk hzm))
    have hZα : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * α' r.toNNReal ω) (Icc (t : ℝ) M.T) := by
      refine Integrable.mono' (hZ2.const_mul M.Λ₀) ?_ ?_
      · refine hprod.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun r hr => ?_))
        simp only [hα', min_eq_left (hrT r hr)]
      · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
        have hb := alphac_bound M θ hM (r.toNNReal : ℝ) (Z r.toNNReal ω)
        simp only [hα', Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (Z r.toNNReal ω), sq_abs (Z r.toNNReal ω)]
    have hdiff : IntegrableOn (fun r => M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)
        (Icc (t : ℝ) M.T) := hint.sub hZα
    have hle : ∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω) ≤
        ∫ r in Icc (t : ℝ) M.T, M.f θ r M.C₀ := by
      refine setIntegral_mono_on hdiff (L34.intOn_fC₀ M θ hM (NNReal.coe_nonneg t) le_rfl)
        measurableSet_Icc fun r hr => ?_
      have hr0 := hmem r hr
      have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0.1
      have hηr := (hηb r.toNNReal (htr r hr) (hrT r hr) ω).2
      have hfm : M.f θ r (η r.toNNReal ω) ≤ M.f θ r M.C₀ :=
        (L34.f_strictMonoOn M hM θ hr0).monotoneOn hηr (mem_Iic.2 le_rfl) hηr
      have hh := hM.h_nonneg θ r hr0 (M.Ih θ r (Z r.toNNReal ω))
      simp only [Model.drift, Model.H, hα', hrr, Q61h.clampT_eq M hr0]
      linarith
    have hsplit : ∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r =
        (∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)) +
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω := by
      rw [← integral_add hdiff hZα]; congr 1; funext r; ring
    have hf := hfwd
    simp only [Model.fwd] at hf
    rw [Lbar_eq_set M θ (by exact_mod_cast ht.le)]
    linarith
  -- integrate under the Girsanov measure
  set Q := S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2)) with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  haveI := hQprob
  calc x = ∫ ω, (x + (J M.T ω - J t ω -
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω)) ∂Q := by
        rw [integral_add (integrable_const x) hMint, hM0, integral_const]
        simp
    _ ≤ ∫ _ω, M.Lbar θ t ∂Q :=
        integral_mono_ae ((integrable_const x).add hMint) (integrable_const _) (hQP.ae_le hpath)
    _ = M.Lbar θ t := by rw [integral_const]; simp

/-- (2.18): for `t < T`, `𝒜^θ_{t,x} ≠ ∅` if and only if `x ≤ L̄^θ_t`. -/
theorem eq218 (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (ht : t < M.T) : (∃ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z) ↔ x ≤ M.Lbar θ t := by
  constructor
  · rintro ⟨η, Z, h⟩; exact le_Lbar M θ hM S t x ht η Z h
  · intro hx
    obtain ⟨N, hN⟩ := (lemma_3_4 M hM S θ t ht 1 one_pos).1 x hx
    exact ⟨_, _, (hN N le_rfl).2.2.2.1⟩

end Q218
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36b

theorem val_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0), t < M.T →
    ∀ v ∈ M.valSet0 S θ t,
      |v| ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
  obtain ⟨C, hC, hb⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t ht v hv
  obtain ⟨x, η, Z, J, I, hA, hR, hI, _, _, rfl⟩ := hv
  have := S.isProb
  -- `R_t ≤ x ≤ L̄_t`
  have hxR : M.R θ t ≤ x := by
    obtain ⟨ω, hω⟩ := hR.exists
    have h := hω t le_rfl ht.le
    simpa [Model.fwd] using h
  have hxL : x ≤ M.Lbar θ t := Q218.le_Lbar M θ hM S t x ht η Z ⟨J, hA⟩
  have hbd := hb M hT hC0 hΛ hM S θ t x ht hxL η Z ⟨J, hA⟩ I hI
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I
  set f : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω
  have hG : ∀ ω, ENNReal.ofReal |∫ r in Icc (t : ℝ) M.T, f ω r| ≤
      ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| := fun ω =>
    (ENNReal.ofReal_le_ofReal MeasureTheory.abs_integral_le_integral_abs).trans
      (Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _))
  have hmain : ENNReal.ofReal |∫ ω, (∫ r in Icc (t : ℝ) M.T, f ω r) ∂Q| ≤
      ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    calc _ ≤ ENNReal.ofReal (∫ ω, |∫ r in Icc (t : ℝ) M.T, f ω r| ∂Q) :=
          ENNReal.ofReal_le_ofReal MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫⁻ ω, ENNReal.ofReal |∫ r in Icc (t : ℝ) M.T, f ω r| ∂Q :=
          Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| ∂volume ∂Q := lintegral_mono hG
      _ ≤ _ := hbd
  have hmono : C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) ≤
      C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
    have ht' : (t : ℝ) < M.T := by exact_mod_cast ht
    gcongr
  have hfin := hmain.trans (ENNReal.ofReal_le_ofReal hmono)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

/-- The bound for `V^P_0(θ; t) = sup valSet0`, which also covers an empty value set. -/
theorem V0P_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ), 0 ≤ t → t < M.T →
      |M.V0P S θ t| ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
  obtain ⟨C, hC, hb⟩ := val_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t h0 ht
  have ht' : t.toNNReal < M.T := by
    rw [← Real.toNNReal_coe (r := M.T)]; exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt h0 ht)).2 ht
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ h0
  have hb' := hb M hT hC0 hΛ hM S θ t.toNNReal ht'
  rw [hcoe] at hb'
  set B := C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)))
  have hB0 : 0 ≤ B := by positivity
  unfold Model.V0P
  rcases (M.valSet0 S θ t.toNNReal).eq_empty_or_nonempty with he | hne
  · rw [he, Real.sSup_empty, abs_zero]; exact hB0
  · have hbdd : BddAbove (M.valSet0 S θ t.toNNReal) :=
      ⟨B, fun v hv => (le_abs_self v).trans (hb' v hv)⟩
    rw [abs_le]
    obtain ⟨v, hv⟩ := hne
    constructor
    · have := neg_abs_le v
      have := hb' v hv
      have := le_csSup hbdd hv
      linarith
    · exact csSup_le ⟨v, hv⟩ fun w hw => (le_abs_self w).trans (hb' w hw)
end Q36b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36c

theorem u0bar_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    M.A27 → ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ), 0 ≤ t → t < M.T →
      |M.u0bar S t + M.cP t| ≤ C * Real.sqrt ((M.T : ℝ) - t) := by
  obtain ⟨C, hC, hb⟩ := Q36b.V0P_bound T C₀ Λ₀
  set K : ℝ := (T : ℝ) + 2 * max Λ₀ 0 + 1 with hK
  have hK0 : 0 < K := by have := T.2; have := le_max_right Λ₀ 0; rw [hK]; linarith
  refine ⟨C * Real.sqrt K, by positivity, ?_⟩
  intro Θ _ M hT hC0 hΛ hM h27 Ω _ S t h0 ht
  have hmem : t ∈ Icc (0:ℝ) M.T := ⟨h0, ht.le⟩
  set B := C * Real.sqrt K * Real.sqrt ((M.T : ℝ) - t) with hB
  have hB0 : 0 ≤ B := by positivity
  have hθ : ∀ θ : Θ, |M.V0P S θ t| ≤ B := by
    intro θ
    refine (hb M hT hC0 hΛ hM S θ t h0 ht).trans ?_
    have hL := R35.Lbar_le_zero M hM θ h0 ht.le
    have hR := (h27.R_bounds θ t hmem).1
    have hle : ((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)) ≤
        ((M.T : ℝ) - t) * K := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have h1 : M.Λ₀ ≤ max Λ₀ 0 := by rw [hΛ]; exact le_max_left _ _
      have h2 : (M.T : ℝ) = T := by rw [hT]
      rw [hK]; linarith
    calc C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)))
        ≤ C * Real.sqrt (((M.T : ℝ) - t) * K) := by gcongr
      _ = B := by
        rw [hB, Real.sqrt_mul (by linarith)]; ring
  have heq : M.u0bar S t + M.cP t = ⨆ θ : Θ, M.V0P S θ t := by
    unfold Model.u0bar; ring
  rw [heq]
  rcases isEmpty_or_nonempty Θ with hE | hN
  · rw [Real.iSup_of_isEmpty, abs_zero]; exact hB0
  · have hbdd : BddAbove (Set.range fun θ : Θ => M.V0P S θ t) :=
      ⟨B, by rintro _ ⟨θ, rfl⟩; exact (le_abs_self _).trans (hθ θ)⟩
    rw [abs_le]
    obtain ⟨θ0⟩ := id hN
    constructor
    · have := le_ciSup hbdd θ0
      have := neg_abs_le (M.V0P S θ0 t)
      have := hθ θ0
      linarith
    · exact ciSup_le fun θ => (le_abs_self _).trans (hθ θ)
end Q36c
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76f

theorem val_le (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C1 : ℝ, 0 < C1 ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (g : ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ s : ℝ, 0 ≤ s → s < M.T → g s ≤ D * Real.sqrt ((M.T : ℝ) - s)) →
      ∀ (θ : Θ) (t' : ℝ≥0) (x : ℝ), t' < M.T → x ≤ M.Lbar θ t' →
      ∀ v ∈ M.valSetWith S g θ t' x, v ≤ Real.sqrt ((M.T : ℝ) - t') *
        (C1 * Real.sqrt (M.Lbar θ t' - x + ((M.T : ℝ) - t' - x)) + D) := by
  obtain ⟨C1, hC1, hb1⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C1, hC1, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S g D hD hg θ t' x ht' hx
  set t : ℝ := (t' : ℝ) with htdef
  have hcoe : ((t' : ℝ≥0) : ℝ) = t := rfl
  have ht : t < M.T := by exact_mod_cast ht'
  set B : ℝ := Real.sqrt ((M.T : ℝ) - t) *
    (C1 * Real.sqrt (M.Lbar θ t - x + ((M.T : ℝ) - t - x)) + D) with hB
  have hB0 : 0 ≤ B := by positivity
  rintro v ⟨η, Z, J, I, hA, hI, hint, hInt, rfl⟩
  have := S.isProb
  have hx' : x ≤ M.Lbar θ t' := by rw [hcoe]; exact hx
  have hbd := hb1 M hT hC0 hΛ hM S θ t' x ht' hx' η Z ⟨J, hA⟩ I hI
  try rw [hcoe] at hbd
  -- the Girsanov measure is a probability measure
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, _⟩, _⟩ := hA
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t' ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t' s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t' ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t' (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t' M.T ht'.le Z _ J I K' hZK hαZ hJ hI).1
  set Q := M.girsanov S t' (M.alpha (fun _ _ => θ) Z) I
  set τ : Ω → ℝ≥0 := M.hitTime θ t' x η Z J with hτ
  set f : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω with hf
  set F : Ω → ℝ := fun ω => (∫ r in Icc (t' : ℝ) (τ ω), f ω r) +
    (if τ ω < M.T then g (τ ω) else 0) with hF
  set B2 : ℝ := D * Real.sqrt ((M.T : ℝ) - t) with hB2
  -- pointwise bound
  have hpt : ∀ᵐ ω ∂S.P, F ω ≤ (∫ r in Icc (t : ℝ) M.T, |f ω r|) + B2 := by
    filter_upwards [hint] with ω hω
    have hτT : τ ω ≤ M.T := hittingBtwn_le ω
    have htτ : t' ≤ τ ω := le_hittingBtwn ht'.le ω
    have h1 : ∫ r in Icc (t' : ℝ) (τ ω), f ω r ≤ ∫ r in Icc (t : ℝ) M.T, |f ω r| := by
      rw [← hcoe]
      refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
      refine setIntegral_mono_set hω.abs (Eventually.of_forall fun _ => abs_nonneg _) ?_
      exact Eventually.of_forall (Icc_subset_Icc le_rfl (by exact_mod_cast hτT))
    have h2 : (if τ ω < M.T then g (τ ω) else 0) ≤ B2 := by
      split_ifs with hlt
      · have hτ0 : (0:ℝ) ≤ τ ω := (τ ω).2
        have hτlt : ((τ ω : ℝ≥0) : ℝ) < M.T := by exact_mod_cast hlt
        have htτ' : t ≤ ((τ ω : ℝ≥0) : ℝ) := by rw [← hcoe]; exact_mod_cast htτ
        have hs : Real.sqrt ((M.T : ℝ) - (τ ω)) ≤ Real.sqrt ((M.T : ℝ) - t) :=
          Real.sqrt_le_sqrt (by linarith)
        calc g (τ ω) ≤ D * Real.sqrt ((M.T : ℝ) - (τ ω)) := hg _ hτ0 hτlt
          _ ≤ B2 := by rw [hB2]; gcongr
      · rw [hB2]; positivity
    simp only [hF]
    linarith
  -- integrate
  have hv : ∫ ω, F ω ∂Q ≤ ∫ ω, max (F ω) 0 ∂Q :=
    integral_mono hInt hInt.pos_part fun ω => le_max_left _ _
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have hfin : ENNReal.ofReal (∫ ω, F ω ∂Q) ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal (∫ ω, F ω ∂Q) ≤ ENNReal.ofReal (∫ ω, max (F ω) 0 ∂Q) :=
          ENNReal.ofReal_le_ofReal hv
      _ ≤ ∫⁻ ω, ENNReal.ofReal (max (F ω) 0) ∂Q :=
          Conv.ofReal_int_le (Eventually.of_forall fun _ => le_max_right _ _)
      _ ≤ ∫⁻ ω, (∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r|) + ENNReal.ofReal B2 ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQP.ae_le hpt, hQP.ae_le hint] with ω hω hiω
          try rw [← hcoe] at hiω
          have hab : 0 ≤ ∫ r in Icc (t : ℝ) M.T, |f ω r| :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
          have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
          calc ENNReal.ofReal (max (F ω) 0)
              ≤ ENNReal.ofReal ((∫ r in Icc (t : ℝ) M.T, |f ω r|) + B2) :=
                ENNReal.ofReal_le_ofReal (max_le hω (by linarith))
            _ = ENNReal.ofReal (∫ r in Icc (t : ℝ) M.T, |f ω r|) + ENNReal.ofReal B2 :=
                ENNReal.ofReal_add hab hB20
            _ ≤ _ := by
                gcongr
                exact Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _)
      _ = (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| ∂volume ∂Q) + ENNReal.ofReal B2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (C1 * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))))
            + ENNReal.ofReal B2 := by gcongr
      _ ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_add (by positivity) (by rw [hB2]; positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.sqrt_mul (by linarith), hB, hB2]
          ring_nf; rfl
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 hfin

end Q76f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q44e

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det'' (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI'' (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma ito_zero'' (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI'' 𝓕 P T, ?_, ?_⟩
  · simp [SimpleIntegrand.eval, zeroSI'']
  · intro u _
    simp [SimpleIntegrand.integral, zeroSI'']

lemma ito_of_ae_zero'' {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W (fun _ _ => 0) J)
    (hH : L2F 𝓕 P T H)
    (h0 : ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)), H r.toNNReal ω = 0) :
    IsItoIntegral 𝓕 P T W H J := by
  obtain ⟨_, hA, Hs, h1, h2⟩ := hJ
  refine ⟨hH, hA, Hs, ?_, h2⟩
  refine h1.congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ω hω
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with r hr
  simp [hr]

end Stoch

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma eta36_le (t : ℝ≥0) (x : ℝ) (n : ℕ) (hC : 0 < M.C₀) (s : ℝ) : M.eta36 θ t x n s ≤ M.C₀ := by
  unfold Model.eta36
  split_ifs
  · unfold Model.If
    exact (Subtype.coe_prop _ : _ ∈ Iic M.C₀)
  · exact le_rfl
  · exact hC.le

/-- Proof of Proposition 4.4: with the contract `(η^{θ;t,x}, 0)` of Lemma 3.4 the agent never quits and
the principal's reward is `−∫_t^T η_s ds ≥ −C₀ (T − t)`; hence the value with quitting is at least
`−C₀ (T − t)` for every new-hire value `g`, as soon as the set of values is bounded above. -/
theorem uWith_ge (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (g : ℝ → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) (x : ℝ) (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal x)) :
    -M.C₀ * ((M.T : ℝ) - t) ≤ M.uWith S g θ t x := by
  have hA22 := hM.a22
  have h31 := hM.a31
  have := S.isProb
  set u : ℝ≥0 := t.toNNReal with hu
  have hut : (u : ℝ) = t := Real.coe_toNNReal t ht0
  have huT : u < M.T := by rw [← NNReal.coe_lt_coe, hut]; exact htT
  have hC0 := hA22.C₀_pos
  rw [← hut] at hx1 hx2
  obtain ⟨N, hN⟩ := (lemma_3_4 M hA22 S θ u huT 1 one_pos).2 h31 x hx1 hx2
  obtain ⟨_, _, _, ⟨J, hAJ⟩, hint, _, hrest⟩ := hN N le_rfl
  have hhit := hrest J hAJ.2.2.1
  set η : ℝ≥0 → Ω → ℝ := fun s _ => M.eta36 θ u x N s with hη
  -- the effort of the zero sensitivity vanishes on `[0, T]`
  have hα0 : ∀ r : ℝ, r ∈ Icc (0:ℝ) M.T → ∀ ω : Ω,
      startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) r.toNNReal ω = 0 := by
    intro r hr ω
    simp only [startAt, Model.alpha]
    split_ifs
    · exact L34.Ih_zero M hA22 θ (by rw [Real.coe_toNNReal _ hr.1]; exact hr)
    · rfl
  have hαform : startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) =
      fun (s : ℝ≥0) (_ : Ω) => (fun r : ℝ => if (u : ℝ) ≤ r then M.Ih θ r 0 else 0) (s : ℝ) := by
    funext s ω
    simp only [startAt, Model.alpha, NNReal.coe_le_coe]
  have hL2 : L2F (S.filt u) S.P M.T
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) := by
    refine ⟨?_, ?_⟩
    · rw [hαform]
      exact prog_det'' _ _ (Measurable.ite measurableSet_Ici hIh measurable_const)
    · have : ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
          ‖startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) s.toNNReal ω‖ₑ ^ 2
            ∂volume ∂S.P = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
        refine setLIntegral_eq_zero measurableSet_Icc ?_
        intro r hr
        simp [hα0 r hr ω]
      rw [this]; exact ENNReal.zero_lt_top
  have hI : IsItoIntegral (S.filt u) S.P M.T S.B
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) (fun _ _ => 0) :=
    ito_of_ae_zero'' (ito_zero'' _ _ _ _) hL2
      (Eventually.of_forall fun ω => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => hα0 r hr ω))
  -- the Girsanov measure is `ℙ`
  have hQ : M.girsanov S u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))
      (fun _ _ => 0) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    have hsq : ∫ r in Icc (u : ℝ) M.T,
        (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [Model.alpha]
      rw [L34.Ih_zero M hA22 θ (by rw [Real.coe_toNNReal _ hr0.1]; exact hr0)]; simp
    simp [hsq]
  -- the running reward is deterministic
  set c : ℝ := ∫ r in Icc (u : ℝ) M.T,
    (M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ)) with hc
  have hfint : IntegrableOn (fun r : ℝ => M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ))
      (Icc (u : ℝ) M.T) := by
    refine (hint.sub (integrableOn_const measure_Icc_lt_top.ne (C := M.C₀))).congr_fun
      (fun r hr => ?_) measurableSet_Icc
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
    simp only [L34.Ih_zero M hA22 θ hr0, Real.coe_toNNReal r hr0.1, Pi.neg_apply, Pi.sub_apply]
    ring
  have hF : ∀ᵐ ω ∂S.P,
      ((∫ r in Icc (u : ℝ) (M.hitTime θ u x η (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) J ω),
          (M.Ih θ r ((fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) - η r.toNNReal ω))
        + (if M.hitTime θ u x η (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) J ω < M.T
          then g (M.hitTime θ u x η (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) J ω) else 0)) = c := by
    filter_upwards [hhit] with ω hω
    rw [hω.2, if_neg (lt_irrefl _), add_zero]
  have hmem : c ∈ M.valSetWith S g θ u x := by
    refine ⟨η, fun _ _ => 0, J, fun _ _ => 0, hAJ, hI, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun ω => hfint
    · rw [hQ]
      exact (integrable_const c).congr (hF.mono fun ω h => h.symm)
    · rw [hQ, integral_congr_ae hF]
      simp
  -- the reward is at least `−C₀ (T − t)`
  have hcge : -M.C₀ * ((M.T : ℝ) - u) ≤ c := by
    have hc' : c = ∫ r in Icc (u : ℝ) M.T,
        (M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ)) := rfl
    rw [hc']
    have hmono := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -M.C₀))
      hfint measurableSet_Icc fun r hr => by
        have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
        rw [L34.Ih_zero M hA22 θ hr0]
        have := eta36_le M θ u x N hC0 ((r.toNNReal : ℝ≥0) : ℝ)
        linarith
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by exact_mod_cast huT.le),
      smul_eq_mul] at hmono
    linarith
  show _ ≤ sSup (M.valSetWith S g θ t.toNNReal x)
  rw [← hu, ← hut]
  exact hcge.trans (le_csSup hbdd hmem)

/-- Proposition 4.4 (proof): `u₁(θ; t, x) ≥ −C₀ (T − t)` for `x ∈ (L̲^θ_t, L̄^θ_t]`. -/
theorem u1_ge (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) (x : ℝ) (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t) :
    -M.C₀ * ((M.T : ℝ) - t) ≤ M.u1 S θ t x := by
  obtain ⟨Cu, hCu, hbu⟩ := Q36c.u0bar_bound M.T M.C₀ M.Λ₀
  have hg : ∀ s : ℝ, 0 ≤ s → s < M.T → M.u0bar S s ≤ Cu * Real.sqrt ((M.T : ℝ) - s) := by
    intro s hs0 hsT
    have h1 := hbu M rfl rfl rfl hM.a22 hM.a31.a27 S s hs0 hsT
    have h2 := hM.a31.cP_nonneg s ⟨hs0, hsT.le⟩
    have := (le_abs_self _).trans h1
    linarith
  obtain ⟨C1, _, hb1⟩ := Q76f.val_le M.T M.C₀ M.Λ₀
  have hut : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  have huT : t.toNNReal < M.T := by rw [← NNReal.coe_lt_coe, hut]; exact htT
  have hx2' : x ≤ M.Lbar θ (t.toNNReal : ℝ≥0) := by rw [hut]; exact hx2
  have hbdd : BddAbove (M.valSetWith S (M.u0bar S) θ t.toNNReal x) :=
    ⟨_, fun w hw => hb1 M rfl rfl rfl hM.a22 S (M.u0bar S) Cu hCu.le hg θ t.toNNReal x huT hx2' w hw⟩
  exact uWith_ge M θ hM S hIh (M.u0bar S) t ht0 htT x hx1 hx2 hbdd

end Q44e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Theorem 7.1 (7.5), lower growth bound: for every `x ≤ L̄^θ_t` there is an admissible committed
contract (the deterministic `η^{θ;t,x}` of Lemma 3.4 (i) with `Z = 0`) whose principal reward is at
least `−C₀ (T − t)`. -/
theorem lower (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) (x : ℝ)
    (hx : x ≤ M.Lbar θ t) :
    ∃ (η Z I : ℝ≥0 → Ω → ℝ), M.InA S θ t x η Z ∧
      IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
      -M.C₀ * ((M.T : ℝ) - t) ≤
        ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) := by
  have := S.isProb
  set u : ℝ≥0 := t with hu
  have hC0 := hM.C₀_pos
  obtain ⟨N, hN⟩ := (lemma_3_4 M hM S θ u ht 1 one_pos).1 x hx
  obtain ⟨_, _, _, hAJ, hint, _⟩ := hN N le_rfl
  set η : ℝ≥0 → Ω → ℝ := fun s _ => M.eta36 θ u x N s with hη
  have hα0 : ∀ r : ℝ, r ∈ Icc (0:ℝ) M.T → ∀ ω : Ω,
      startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) r.toNNReal ω = 0 := by
    intro r hr ω
    simp only [startAt, Model.alpha]
    split_ifs
    · exact L34.Ih_zero M hM θ (by rw [Real.coe_toNNReal _ hr.1]; exact hr)
    · rfl
  have hαform : startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) =
      fun (s : ℝ≥0) (_ : Ω) => (fun r : ℝ => if (u : ℝ) ≤ r then M.Ih θ r 0 else 0) (s : ℝ) := by
    funext s ω
    simp only [startAt, Model.alpha, NNReal.coe_le_coe]
  have hL2 : L2F (S.filt u) S.P M.T
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) := by
    refine ⟨?_, ?_⟩
    · rw [hαform]
      exact Q44e.prog_det'' _ _ (Measurable.ite measurableSet_Ici hIh measurable_const)
    · have : ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
          ‖startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ))) s.toNNReal ω‖ₑ ^ 2
            ∂volume ∂S.P = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω => ?_)
        refine setLIntegral_eq_zero measurableSet_Icc ?_
        intro r hr
        simp [hα0 r hr ω]
      rw [this]; exact ENNReal.zero_lt_top
  have hI : IsItoIntegral (S.filt u) S.P M.T S.B
      (startAt u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))) (fun _ _ => 0) :=
    Q44e.ito_of_ae_zero'' (Q44e.ito_zero'' _ _ _ _) hL2
      (Eventually.of_forall fun ω => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => hα0 r hr ω))
  have hQ : M.girsanov S u (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)))
      (fun _ _ => 0) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    have hsq : ∫ r in Icc (u : ℝ) M.T,
        (M.alpha (fun _ _ => θ) (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
      simp only [Model.alpha]
      rw [L34.Ih_zero M hM θ (by rw [Real.coe_toNNReal _ hr0.1]; exact hr0)]; simp
    simp [hsq]
  set c : ℝ := ∫ r in Icc (u : ℝ) M.T,
    (M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ)) with hc
  have hfint : IntegrableOn (fun r : ℝ => M.Ih θ r 0 - M.eta36 θ u x N ((r.toNNReal : ℝ≥0) : ℝ))
      (Icc (u : ℝ) M.T) := by
    refine (hint.sub (integrableOn_const measure_Icc_lt_top.ne (C := M.C₀))).congr_fun
      (fun r hr => ?_) measurableSet_Icc
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
    simp only [L34.Ih_zero M hM θ hr0, Real.coe_toNNReal r hr0.1, Pi.neg_apply, Pi.sub_apply]
    ring
  have hcge : -M.C₀ * ((M.T : ℝ) - u) ≤ c := by
    have hmono := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -M.C₀))
      hfint measurableSet_Icc fun r hr => by
        have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2⟩
        rw [L34.Ih_zero M hM θ hr0]
        have := Q44e.eta36_le M θ u x N hC0 ((r.toNNReal : ℝ≥0) : ℝ)
        linarith
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by exact_mod_cast ht.le),
      smul_eq_mul] at hmono
    linarith
  refine ⟨η, fun _ _ => 0, fun _ _ => 0, hAJ, hI, ?_⟩
  rw [hQ]
  have hconst : ∀ ω : Ω, (∫ r in Icc (u : ℝ) M.T,
      (M.Ih θ r ((fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) - η r.toNNReal ω)) = c :=
    fun ω => rfl
  simp only [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hcge

/-- Theorem 7.1 (7.5), upper growth bound: every admissible committed contract gives the principal
at most `C √((T − t)(L̄^θ_t − x + T − t − x))`, with `C` depending only on `T, C₀, Λ₀`. -/
theorem upper (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by
  obtain ⟨C, hC, hb⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t x ht hx η Z hA I hI
  have hbd := hb M hT hC0 hΛ hM S θ t x ht hx η Z hA I hI
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I
  set F : Ω → ℝ := fun ω =>
    ∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω) with hF
  have hB0 : 0 ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) := by
    positivity
  have h1 : ∀ ω, ‖F ω‖ₑ ≤ ∫⁻ r in Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| := by
    intro ω
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    funext r
    exact Real.enorm_eq_ofReal_abs _
  have h2 : ∫⁻ ω, ‖F ω‖ₑ ∂Q ≤ ENNReal.ofReal
      (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    (lintegral_mono h1).trans hbd
  have h3 : ‖∫ ω, F ω ∂Q‖ₑ ≤ ENNReal.ofReal
      (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    (enorm_integral_le_lintegral_enorm _).trans h2
  rw [← ofReal_norm_eq_enorm] at h3
  exact (Real.le_norm_self _).trans ((ENNReal.ofReal_le_ofReal_iff hB0).1 h3)

end Q71b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The modified payment of (4.11): on `[t, t + δ/n)` the payment is lowered so that the drift
`f(θ; s, η_s)` drops by `n`; afterwards it is unchanged. -/
noncomputable def shiftEta {Ω : Type} (t : ℝ≥0) (δ n : ℝ) (η : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun r ω => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω

/-- Measurability of `p ↦ I_f(θ; s(p), g(p))` on a measurable set where it is well defined. -/
lemma If_measSet' (hM : M.A22) {α : Type} [MeasurableSpace α] (A : Set α) (hA : MeasurableSet A)
    (s g : α → ℝ) (hs : Measurable s) (hg : Measurable g)
    (hAT : ∀ p ∈ A, s p ∈ Icc (0:ℝ) M.T) (hgle : ∀ p ∈ A, g p ≤ M.f θ (s p) M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {p | M.If θ (s p) (g p) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {p | M.If θ (s p) (g p) ≤ a} = A := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hp; exact le_trans (L34.If_spec M hM θ (hAT p hp) (hgle p hp)).1 ha
    rw [this]; exact hA
  · have : A ∩ {p | M.If θ (s p) (g p) ≤ a} = A ∩ {p | g p ≤ M.f θ (s p) a} := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hp
      exact L34.If_le_iff M hM θ (hAT p hp) (hgle p hp) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (hs.prodMk measurable_const))

/-- Proof of Proposition 4.1 / Theorem 7.1 (i): the contract (4.11) is admissible. If
`(η, Z) ∈ 𝒜^θ_{t,x+δ}` (with continuous Itô integral `J`), `δ > 0`, `n > 0` and `t + δ/n ≤ T`, then
`(ηⁿ, Z) ∈ 𝒜^θ_{t,x}` with the same `J`, and `ηⁿ ≤ η` on `[t, T]`. -/
theorem shift_admissible (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (x δ n : ℝ) (hδ : 0 < δ) (hn : 0 < n) (hδn : (t : ℝ) + δ / n ≤ M.T)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t (x + δ) η Z J) :
    M.InAWith S θ t x (shiftEta M θ t δ n η) Z J ∧
      ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, shiftEta M θ t δ n η r ω ≤ η r ω := by
  obtain ⟨⟨hηp, K, hηb⟩, hZ, hJ, hae⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  have hC0 := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  set ηn := shiftEta M θ t δ n η with hηn
  set K1 : ℝ := max K 0 with hK1
  -- the region where the payment is modified lies in `[t, T]`
  have hreg : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n →
      (r : ℝ) ∈ Icc (0:ℝ) M.T ∧ r ≤ M.T := by
    intro r h1 h2
    have : (r : ℝ) ≤ M.T := by linarith
    exact ⟨⟨r.2, this⟩, by exact_mod_cast this⟩
  have hy : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n → ∀ ω,
      M.f θ r (η r ω) - n ≤ M.f θ r M.C₀ := by
    intro r h1 h2 ω
    obtain ⟨hr, hrT⟩ := hreg r h1 h2
    have h3 := (hηb r h1 hrT ω).2
    have h4 : M.f θ r (η r ω) ≤ M.f θ r M.C₀ :=
      (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 h3) (mem_Iic.2 le_rfl) h3
    linarith
  -- uniform lower bound on the modified part
  set B : ℝ := 2 * M.Λ₀ * (-M.f θ 0 (-K1) + M.ρ M.T + n) with hB
  have hlow : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n → ∀ ω,
      M.C₀ - Real.sqrt B ≤ M.If θ r (M.f θ r (η r ω) - n) := by
    intro r h1 h2 ω
    obtain ⟨hr, hrT⟩ := hreg r h1 h2
    have hsq := L34.If_sq M hM θ hr (hy r h1 h2 ω)
    have hηr := hηb r h1 hrT ω
    have hK1η : -K1 ≤ η r ω := le_trans (neg_le_neg (le_max_left _ _)) hηr.1
    have hK1C : -K1 ≤ M.C₀ := by
      have : -K1 ≤ 0 := neg_nonpos.2 (le_max_right _ _); linarith
    have hfm : M.f θ r (-K1) ≤ M.f θ r (η r ω) :=
      (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 hK1C) (mem_Iic.2 hηr.2) hK1η
    have hfu := hM.f_unif θ r hr 0 ⟨le_rfl, hT0⟩ (-K1) hK1C
    have hρ : M.ρ |(r : ℝ) - 0| ≤ M.ρ M.T := by
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)]
      exact hM.modulus.mono (mem_Ici.2 r.2) (mem_Ici.2 hT0) hr.2
    have hfC := hM.f_le θ r hr M.C₀ le_rfl
    have h1' : -M.f θ r (-K1) ≤ -M.f θ 0 (-K1) + M.ρ M.T := by
      have := (abs_le.1 hfu).1; linarith
    have hle : M.f θ r M.C₀ - (M.f θ r (η r ω) - n) ≤ -M.f θ 0 (-K1) + M.ρ M.T + n := by
      have : -1 / M.Λ₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hΛ
      linarith
    have hsq' : (M.C₀ - M.If θ r (M.f θ r (η r ω) - n)) ^ 2 ≤ B := by
      rw [hB]
      calc _ ≤ 2 * M.Λ₀ * (M.f θ r M.C₀ - (M.f θ r (η r ω) - n)) := hsq
        _ ≤ _ := by gcongr
    have := Real.le_sqrt_of_sq_le hsq'
    have h5 : M.C₀ - M.If θ r (M.f θ r (η r ω) - n) ≤ Real.sqrt B :=
      le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq')
    linarith
  -- `ηⁿ ≤ η` on `[t, T]`
  have hle : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, ηn r ω ≤ η r ω := by
    intro r h1 h2 ω
    simp only [hηn, shiftEta]
    split_ifs with hc
    · obtain ⟨hr, _⟩ := hreg r hc.1 hc.2
      have hsp := L34.If_spec M hM θ hr (hy r hc.1 hc.2 ω)
      have hηr := hηb r h1 h2 ω
      by_contra hcon
      push_neg at hcon
      have := (L34.f_strictMonoOn M hM θ hr) (mem_Iic.2 hηr.2) (mem_Iic.2 hsp.1) hcon
      rw [hsp.2] at this
      linarith
    · exact le_rfl
  refine ⟨⟨⟨?_, ?_⟩, hZ, hJ, ?_⟩, hle⟩
  · -- progressive measurability
    intro i
    letI : MeasurableSpace Ω := S.filt t i
    have hηi := (hηp i).measurable
    refine Measurable.stronglyMeasurable ?_
    apply measurable_of_Iic
    intro a
    set A : Set (Set.Iic i × Ω) :=
      {p | t ≤ (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : ℝ) < t + δ / n} with hAdef
    have hs : Measurable fun p : Set.Iic i × Ω => (((p.1 : ℝ≥0)) : ℝ) :=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hAm : MeasurableSet A := by
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le measurable_const (by fun_prop)
      · exact measurableSet_lt hs measurable_const
    have hg : Measurable fun p : Set.Iic i × Ω =>
        M.f θ ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) - n :=
      (hM.f_meas.comp (measurable_const.prodMk (hs.prodMk hηi))).sub measurable_const
    have key : (fun p : Set.Iic i × Ω => ηn p.1 p.2) ⁻¹' Iic a =
        (A ∩ {p | M.If θ ((p.1 : ℝ≥0) : ℝ) (M.f θ ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) - n) ≤ a}) ∪
          (Aᶜ ∩ {p | η p.1 p.2 ≤ a}) := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq,
        hAdef, hηn, shiftEta]
      split_ifs with hc <;> tauto
    rw [key]
    refine MeasurableSet.union ?_ (hAm.compl.inter (measurableSet_le hηi measurable_const))
    refine If_measSet' M θ hM A hAm _ _ hs hg ?_ ?_ a
    · intro p hp; exact (hreg p.1 hp.1 hp.2).1
    · intro p hp; exact hy p.1 hp.1 hp.2 p.2
  · -- bounds
    refine ⟨max K1 (Real.sqrt B - M.C₀), fun r h1 h2 ω => ⟨?_, ?_⟩⟩
    · simp only [hηn, shiftEta]
      split_ifs with hc
      · have := hlow r hc.1 hc.2 ω
        have : -(max K1 (Real.sqrt B - M.C₀)) ≤ -(Real.sqrt B - M.C₀) :=
          neg_le_neg (le_max_right _ _)
        linarith
      · have := (hηb r h1 h2 ω).1
        have : -(max K1 (Real.sqrt B - M.C₀)) ≤ -K :=
          neg_le_neg ((le_max_left K 0).trans (le_max_left _ _))
        linarith
    · exact (hle r h1 h2 ω).trans (hηb r h1 h2 ω).2
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae] with ω ⟨hint, hfin⟩
    set c : ℝ → ℝ := (Ico (t : ℝ) (t + δ / n)).indicator (fun _ => n) with hc
    have hdrift : ∀ r ∈ Icc (t : ℝ) M.T,
        M.drift θ ηn Z ω r = M.drift θ η Z ω r - c r := by
      intro r hr
      have hr0 : (0 : ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
      have htr : t ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
      simp only [Model.drift, hηn, shiftEta, hc, Real.coe_toNNReal _ hr0]
      by_cases h2 : r < t + δ / n
      · have hcond : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := by
          rw [Real.coe_toNNReal _ hr0]; exact ⟨htr, h2⟩
        rw [if_pos ⟨htr, h2⟩, indicator_of_mem (show r ∈ Ico (t : ℝ) (t + δ / n) from ⟨hr.1, h2⟩)]
        have hcond' : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := hcond
        have hsp := L34.If_spec M hM θ (y := M.f θ r (η r.toNNReal ω) - n) ⟨hr0, hr.2⟩
          (by
            have := hy r.toNNReal hcond'.1 hcond'.2 ω
            rwa [Real.coe_toNNReal _ hr0] at this)
        rw [hsp.2]
        ring
      · have hcond : ¬ (t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n) := by
          rw [Real.coe_toNNReal _ hr0]; tauto
        rw [if_neg (fun h => h2 h.2), indicator_of_notMem (show r ∉ Ico (t : ℝ) (t + δ / n) from
          fun h => h2 h.2)]
        ring
    have hcint : IntegrableOn c (Icc (t : ℝ) M.T) :=
      ((integrableOn_const measure_Ico_lt_top.ne (C := n)).integrable_indicator
        measurableSet_Ico).integrableOn
    have hint' : IntegrableOn (M.drift θ ηn Z ω) (Icc (t : ℝ) M.T) :=
      (hint.sub hcint).congr_fun (fun r hr => (hdrift r hr).symm) measurableSet_Icc
    refine ⟨hint', ?_⟩
    have hci : ∫ r in Icc (t : ℝ) M.T, c r = δ := by
      rw [hc, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        setIntegral_const]
      have hsub : Ico (t : ℝ) (t + δ / n) ∩ Icc (t : ℝ) M.T = Ico (t : ℝ) (t + δ / n) :=
        inter_eq_left.2 (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
      rw [hsub, Real.volume_real_Ico_of_le (by
        have : 0 ≤ δ / n := by positivity
        linarith), smul_eq_mul]
      field_simp
      ring
    have hI : ∫ r in Icc (t : ℝ) M.T, M.drift θ ηn Z ω r =
        (∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r) - δ := by
      rw [setIntegral_congr_fun measurableSet_Icc hdrift, integral_sub hint hcint, hci]
    simp only [Model.fwd] at hfin ⊢
    rw [hI]
    linarith

end Q71e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71f

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- A progressive process has measurable paths on `[a, T]`. -/
lemma path_aesm {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)) := by
  have h1 : StronglyMeasurable (fun r : ℝ => u (min r.toNNReal T) ω) :=
    (Conv.prog_joint hu T).comp_measurable (measurable_id.prodMk measurable_const)
  refine h1.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr => by simp only [Conv.min_toNNReal hr.2]

/-- The principal's committed reward `ω ↦ ∫_t^T (I^h(θ; r, Z_r) − η_r) dr` is measurable. -/
lemma reward_meas (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (t : ℝ≥0) (η Z : ℝ≥0 → Ω → ℝ) (hη : IsStronglyProgressive 𝓕 η)
    (hZ : IsStronglyProgressive 𝓕 Z) :
    StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) M.T,
      (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)) := by
  have hIh := Q61h.Ih_meas M θ hM
  have hZj := (Conv.prog_joint hZ M.T).measurable
  have hηj := (Conv.prog_joint hη M.T).measurable
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2) - η (min p.1.toNNReal M.T) p.2) :=
    ((hIh.comp (measurable_fst.prodMk hZj)).sub hηj).stronglyMeasurable
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc (t : ℝ) M.T))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨le_trans (NNReal.coe_nonneg t) hr.1, hr.2⟩
  simp only [Conv.min_toNNReal hr.2, Q61h.clampT_eq M hr0]

/-- The committed reward is integrable under `ℙ^{θ,Z}` (by the estimate behind (2.20)). -/
theorem reward_integrable (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (ht : t < M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t) (η Z : ℝ≥0 → Ω → ℝ)
    (hA : M.InA S θ t x η Z) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I) :
    Integrable (fun ω => ∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
      (M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) := by
  obtain ⟨C, _, hb⟩ := Q36.reward_bound M.T M.C₀ M.Λ₀
  have hbd := hb M rfl rfl rfl hM S θ t x ht hx η Z hA I hI
  obtain ⟨J, ⟨hηp, _⟩, ⟨hZp, _⟩, _⟩ := hA
  refine ⟨(reward_meas M θ hM t η Z hηp hZp).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top)
  refine lintegral_mono fun ω => ?_
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1
  funext r
  exact Real.enorm_eq_ofReal_abs _

/-- **Theorem 7.1 (i)**: `u^S_0(θ; t, ·)` is decreasing on `(−∞, L̄^θ_t]`. -/
theorem monotone (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) (x x' : ℝ)
    (hxx' : x ≤ x') (hx' : x' ≤ M.Lbar θ t) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x' η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
  rcases eq_or_lt_of_le hxx' with heq | hlt
  · rw [heq]
  have hx : x ≤ M.Lbar θ t := hxx'.trans hx'
  obtain ⟨C, _, hup⟩ := Q71b.upper M.T M.C₀ M.Λ₀
  have hbdd : BddAbove {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
    refine ⟨C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))), ?_⟩
    rintro v ⟨η, Z, I, hA, hI, rfl⟩
    exact hup M rfl rfl rfl hM S θ t x ht hx η Z hA I hI
  have hne : Set.Nonempty {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x' η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
    obtain ⟨η, Z, I, hA, hI, _⟩ := Q71b.lower M θ hM S hIh t ht x' hx'
    exact ⟨_, η, Z, I, hA, hI, rfl⟩
  refine csSup_le hne ?_
  rintro v ⟨η, Z, I, ⟨J, hAJ⟩, hI, rfl⟩
  -- the shifted contract
  set δ : ℝ := x' - x with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hTt : 0 < (M.T : ℝ) - t := by
    have : (t : ℝ) < M.T := by exact_mod_cast ht
    linarith
  set n : ℝ := δ / ((M.T : ℝ) - t) with hn
  have hn0 : 0 < n := div_pos hδ0 hTt
  have hδn : (t : ℝ) + δ / n ≤ M.T := by
    rw [hn, div_div_cancel₀ hδ0.ne']; linarith
  have hx'eq : x' = x + δ := by rw [hδ]; ring
  rw [hx'eq] at hAJ
  obtain ⟨hAn, hle⟩ := Q71e.shift_admissible M θ hM S t x δ n hδ0 hn0 hδn η Z J hAJ
  set ηn := Q71e.shiftEta M θ t δ n η with hηn
  have hmem : (∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω))
      ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)) ∈ {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ,
        M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := ⟨ηn, Z, I, ⟨J, hAn⟩, hI, rfl⟩
  refine le_trans ?_ (le_csSup hbdd hmem)
  -- compare the rewards path by path
  have hint1 := reward_integrable M θ hM S t ht (x + δ) (by rw [← hx'eq]; exact hx') η Z ⟨J, hAJ⟩ I hI
  have hint2 := reward_integrable M θ hM S t ht x hx ηn Z ⟨J, hAn⟩ I hI
  refine integral_mono hint1 hint2 fun ω => ?_
  obtain ⟨⟨hηp, Kη, hηb⟩, _⟩ := hAJ
  obtain ⟨⟨hηnp, Kn, hηnb⟩, _⟩ := hAn
  -- `d = η − ηⁿ` is integrable on `[t, T]`
  set d : ℝ → ℝ := fun r => η r.toNNReal ω - ηn r.toNNReal ω with hd
  have hdm : AEStronglyMeasurable d (volume.restrict (Icc (t : ℝ) M.T)) :=
    (path_aesm hηp M.T t ω).sub (path_aesm hηnp M.T t ω)
  have hdb : ∀ r ∈ Icc (t : ℝ) M.T, ‖d r‖ ≤ Kn + M.C₀ := by
    intro r hr
    have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
    have h2 : r.toNNReal ≤ M.T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have a1 := hle r.toNNReal h1 h2 ω
    have a2 := (hηnb r.toNNReal h1 h2 ω).1
    have a3 := (hηb r.toNNReal h1 h2 ω).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hd]; linarith)]
    simp only [hd]; linarith
  have hdint : IntegrableOn d (Icc (t : ℝ) M.T) :=
    Integrable.mono' (integrableOn_const measure_Icc_lt_top.ne (C := Kn + M.C₀)) hdm
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hdb))
  have hd0 : ∀ r ∈ Icc (t : ℝ) M.T, 0 ≤ d r := by
    intro r hr
    have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
    have h2 : r.toNNReal ≤ M.T := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [hd]; linarith [hle r.toNNReal h1 h2 ω]
  set g : ℝ → ℝ := fun r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω with hg
  have hgn : ∀ r, M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω = g r + d r := by
    intro r; simp only [hg, hd]; ring
  simp only [hgn]
  by_cases hgi : IntegrableOn g (Icc (t : ℝ) M.T)
  · rw [integral_add hgi hdint]
    have : 0 ≤ ∫ r in Icc (t : ℝ) M.T, d r := setIntegral_nonneg measurableSet_Icc hd0
    simp only [hg] at this ⊢
    linarith
  · have hgdi : ¬ IntegrableOn (fun r => g r + d r) (Icc (t : ℝ) M.T) := by
      intro h
      apply hgi
      have := h.sub hdint
      refine this.congr_fun (fun r _ => ?_) measurableSet_Icc
      simp
    rw [integral_undef hgdi, integral_undef hgi]

end Q71f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace HitM

/-- For a path continuous on `[t, T]` and `t ≤ r < T`, the first entrance time of `(−∞, 0]` is at
most `r` iff the path is `≤ 0` somewhere on `[t, r]`. -/
lemma hit_le_iff {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (ω : Ω) {t T r : ℝ≥0}
    (hc : ContinuousOn (fun s => u s ω) (Icc t T)) (hrT : r < T) :
    hittingBtwn u (Iic 0) t T ω ≤ r ↔ ∃ s ∈ Icc t r, u s ω ≤ 0 := by
  constructor
  · intro h
    unfold hittingBtwn at h
    split_ifs at h with hex
    · have hcl : IsClosed (Icc t T ∩ (fun s => u s ω) ⁻¹' Iic 0) :=
        hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hne : (Icc t T ∩ (fun s => u s ω) ⁻¹' Iic 0).Nonempty := by
        obtain ⟨j, hj, hjs⟩ := hex; exact ⟨j, hj, hjs⟩
      have hmem := hcl.csInf_mem hne ⟨t, fun j hj => hj.1.1⟩
      exact ⟨_, ⟨hmem.1.1, h⟩, hmem.2⟩
    · exact absurd h (not_le.2 hrT)
  · rintro ⟨s, hs, hs0⟩
    exact (hittingBtwn_le_of_mem hs.1 (hs.2.trans hrT.le) (mem_Iic.2 hs0)).trans hs.2

/-- The countable set `{t, r} ∪ ℚ` (in `ℝ≥0`). -/
def Dset (t r : ℝ≥0) : Set ℝ≥0 := insert t (insert r (range fun q : ℚ => (q : ℝ).toNNReal))

lemma Dset_countable (t r : ℝ≥0) : (Dset t r).Countable :=
  ((countable_range _).insert _).insert _

/-- A continuous path on `[t, r]` is `≤ 0` somewhere iff it is `< 1/(k+1)` at some point of the
countable set `Dset t r ∩ [t, r]`, for every `k`. -/
lemma exists_le_iff {p : ℝ≥0 → ℝ} {t r : ℝ≥0} (htr : t ≤ r) (hc : ContinuousOn p (Icc t r)) :
    (∃ s ∈ Icc t r, p s ≤ 0) ↔
      ∀ k : ℕ, ∃ q ∈ Dset t r ∩ Icc t r, p q < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hs, hps⟩ k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc s hs) _ hε
    rcases eq_or_lt_of_le htr with heq | hlt
    · refine ⟨t, ⟨mem_insert _ _, left_mem_Icc.2 htr⟩, ?_⟩
      have hst : s = t := le_antisymm (heq ▸ hs.2) hs.1
      rw [← hst]; linarith
    · set a : ℝ := max (t : ℝ) ((s : ℝ) - δ)
      set b : ℝ := min (r : ℝ) ((s : ℝ) + δ)
      have hab : a < b := by
        have h1 : (t : ℝ) < r := by exact_mod_cast hlt
        have h2 : (t : ℝ) ≤ s := by exact_mod_cast hs.1
        have h3 : (s : ℝ) ≤ r := by exact_mod_cast hs.2
        exact max_lt (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hqt : (t : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hqt.le
      have hqc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have hqI : (q : ℝ).toNNReal ∈ Icc t r := by
        constructor
        · rw [← NNReal.coe_le_coe, hqc]; exact hqt.le
        · rw [← NNReal.coe_le_coe, hqc]; exact (lt_of_lt_of_le hq2 (min_le_left _ _)).le
      refine ⟨(q : ℝ).toNNReal, ⟨mem_insert_of_mem _ (mem_insert_of_mem _ ⟨q, rfl⟩), hqI⟩, ?_⟩
      have hd : dist ((q : ℝ).toNNReal) s < δ := by
        rw [NNReal.dist_eq, hqc, abs_lt]
        constructor
        · linarith [lt_of_le_of_lt (le_max_right _ _) hq1]
        · linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]
      have := hcont hqI hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.2]
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, left_mem_Icc.2 htr⟩ hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hne m hm)
    obtain ⟨q, hq, hpq⟩ := h k
    have := hmin hq.2
    simp only [mem_setOf_eq] at this
    linarith

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The lower barrier is continuous in time on `[t, T]`. -/
lemma Lund_cont (h31 : M.A31) (t : ℝ≥0) :
    ContinuousOn (fun s : ℝ≥0 => M.Lund θ s) (Icc t M.T) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hΛ := h31.Λ₁_pos
  refine ⟨ε / M.Λ₁, div_pos hε hΛ, fun {y} hy hd => ?_⟩
  have hy0 : (y : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, by exact_mod_cast hy.2⟩
  have hs0 : (s : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, by exact_mod_cast hs.2⟩
  have hl := h31.Lund_lip θ y hy0 s hs0
  rw [NNReal.dist_eq] at hd
  rw [Real.dist_eq]
  calc |M.Lund θ y - M.Lund θ s| ≤ M.Λ₁ * |(y : ℝ) - s| := hl
    _ < M.Λ₁ * (ε / M.Λ₁) := mul_lt_mul_of_pos_left hd hΛ
    _ = ε := by field_simp

/-- The drift integral `ω ↦ ∫_t^s [f(θ; r, η_r) + H(θ; r, Z_r)] dr` is measurable for `s ≤ T`. -/
lemma drift_int_meas (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (t : ℝ≥0) (η Z : ℝ≥0 → Ω → ℝ) (hη : IsStronglyProgressive 𝓕 η)
    (hZ : IsStronglyProgressive 𝓕 Z) (s : ℝ≥0) (hsT : s ≤ M.T) :
    StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) := by
  have hIh := Q61h.Ih_meas M θ hM
  have hZj := (Conv.prog_joint hZ M.T).measurable
  have hηj := (Conv.prog_joint hη M.T).measurable
  have hc : Measurable (fun p : ℝ × Ω => Q61h.clampT M p.1) :=
    (Q61h.measurable_clampT M).comp measurable_fst
  have hI : Measurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)) :=
    hIh.comp (measurable_fst.prodMk hZj)
  have hf : Measurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal M.T) p.2)) :=
    hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηj))
  have hh : Measurable (fun p : ℝ × Ω =>
      M.h θ (Q61h.clampT M p.1) (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2))) :=
    hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      M.f θ (Q61h.clampT M p.1) (η (min p.1.toNNReal M.T) p.2) +
      (Z (min p.1.toNNReal M.T) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)
        - M.h θ (Q61h.clampT M p.1)
            (M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)))) :=
    (hf.add ((hZj.mul hI).sub hh)).stronglyMeasurable
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc (t : ℝ) s))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have hrT : r ≤ M.T := hr.2.trans (by exact_mod_cast hsT)
  have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨le_trans (NNReal.coe_nonneg t) hr.1, hrT⟩
  simp only [Model.drift, Model.H, Conv.min_toNNReal hrT, Q61h.clampT_eq M hr0]

/-- The forward utility minus the lower barrier, `ω ↦ 𝒳_s − L̲^θ_s`, is measurable for `s ≤ T`. -/
lemma gap_meas (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) (s : ℝ≥0) (hsT : s ≤ M.T) :
    Measurable (fun ω => M.fwd θ t x η Z J s ω - M.Lund θ s) := by
  obtain ⟨⟨hηp, _⟩, ⟨hZp, _⟩, ⟨⟨_, hJad, _⟩, _⟩, _⟩ := hA
  have h1 := (drift_int_meas M θ hM t η Z hηp hZp s hsT).measurable
  have hJs : Measurable (J s) := ((hJad s).mono ((S.filt t).le s)).measurable
  have hJt : Measurable (J t) := ((hJad t).mono ((S.filt t).le t)).measurable
  simp only [Model.fwd]
  exact (((measurable_const.sub h1).add (hJs.sub hJt))).sub measurable_const

/-- Almost surely the path `s ↦ 𝒳_s − L̲^θ_s` is continuous on `[t, T]`. -/
lemma gap_cont (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) (htT : t ≤ M.T) :
    ∀ᵐ ω ∂S.P, ContinuousOn (fun s => M.fwd θ t x η Z J s ω - M.Lund θ s) (Icc t M.T) := by
  obtain ⟨_, _, ⟨_, hJc⟩, hdr⟩ := hA
  filter_upwards [hJc, hdr] with ω hJ hd
  have hint : IntegrableOn (M.drift θ η Z ω) (uIcc (t : ℝ) M.T) := by
    rw [uIcc_of_le (by exact_mod_cast htT)]; exact hd.1
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by exact_mod_cast htT)] at hprim
  have hprim' : ContinuousOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, M.drift θ η Z ω r) (Icc t M.T) :=
    hprim.comp NNReal.continuous_coe.continuousOn fun s hs =>
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have heq : EqOn (fun s : ℝ≥0 => ∫ r in (t : ℝ)..s, M.drift θ η Z ω r)
      (fun s : ℝ≥0 => ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) (Icc t M.T) := by
    intro s hs
    simp only
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hs.1), integral_Icc_eq_integral_Ioc]
  have hc2 := (hprim'.congr heq.symm)
  have : ContinuousOn (fun s : ℝ≥0 => (x - ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) +
      (J s ω - J t ω) - M.Lund θ s) (Icc t M.T) :=
    ((continuousOn_const.sub hc2).add (hJ.sub continuousOn_const)).sub (Lund_cont M θ h31 t)
  exact this

/-- **The quitting time is a random variable**: `τ^{θ;t,x,η,Z}` is a.e.-measurable. -/
theorem hitTime_aemeas (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) :
    AEMeasurable (M.hitTime θ t x η Z J) S.P := by
  have hG := gap_cont M θ h31 S t x η Z J hA htT
  refine NullMeasurable.aemeasurable ?_
  show @Measurable (NullMeasurableSpace Ω S.P) ℝ≥0 _ _ (M.hitTime θ t x η Z J)
  refine measurable_of_Iic (δ := NullMeasurableSpace Ω S.P) fun r => ?_
  change NullMeasurableSet (M.hitTime θ t x η Z J ⁻¹' Iic r) S.P
  by_cases hrT : M.T ≤ r
  · have : M.hitTime θ t x η Z J ⁻¹' Iic r = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (hittingBtwn_le ω).trans hrT
    rw [this]; exact MeasurableSet.univ.nullMeasurableSet
  push Not at hrT
  by_cases htr : r < t
  · have : M.hitTime θ t x η Z J ⁻¹' Iic r = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le htr (le_hittingBtwn htT ω)
    rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  push Not at htr
  set E : Set Ω := ⋂ k : ℕ, ⋃ q ∈ Dset t r ∩ Icc t r,
    {ω | M.fwd θ t x η Z J q ω - M.Lund θ q < 1 / ((k : ℝ) + 1)} with hE
  have hEm : MeasurableSet E := by
    refine MeasurableSet.iInter fun k => ?_
    refine MeasurableSet.biUnion ((Dset_countable t r).mono inter_subset_left) fun q hq => ?_
    exact measurableSet_lt (gap_meas M θ hM S t x η Z J hA q (hq.2.2.trans hrT.le))
      measurable_const
  refine hEm.nullMeasurableSet.congr ?_
  filter_upwards [hG] with ω hω
  have hω' : ContinuousOn (fun s => M.fwd θ t x η Z J s ω - M.Lund θ s) (Icc t r) :=
    hω.mono (Icc_subset_Icc le_rfl hrT.le)
  have h1 := hit_le_iff (fun s ω => M.fwd θ t x η Z J s ω - M.Lund θ s) ω hω hrT
  have h2 := exists_le_iff htr hω'
  show (ω ∈ E) = (ω ∈ M.hitTime θ t x η Z J ⁻¹' Iic r)
  apply propext
  rw [hE, mem_preimage, mem_Iic]
  simp only [mem_iInter, mem_iUnion, mem_setOf_eq, exists_prop]
  rw [← h2]
  exact h1.symm

end HitM
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q41a

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- Pointwise: `f(θ; r, η) + H(θ; r, z) ≤ z I^h(θ; r, z)` for `η ≤ C₀`. -/
lemma drift_le (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) {e : ℝ} (he : e ≤ M.C₀)
    (z : ℝ) : M.f θ r e + M.H θ r z ≤ z * M.Ih θ r z := by
  have h1 := hM.f_le θ r hr e he
  have h2 := hM.h_nonneg θ r hr (M.Ih θ r z)
  have hΛ := LB.Λ_pos M hM
  have : -1 / M.Λ₀ < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
  unfold Model.H
  linarith

/-- Proof of Proposition 4.1 (p. 21): since `f < 0` and `H̃ ≤ 0`, the distance of the forward process to
the lower barrier is bounded below by its start, the martingale part under `ℙ^{θ,Z}`, and the
Lipschitz drift of the barrier:
`𝒳_s − L̲^θ_s ≥ x − L̲^θ_t + (J_s − J_t − ∫_t^s Z_r I^h(θ; r, Z_r) dr) − Λ₁ (s − t)`. -/
theorem fwd_lower {Ω : Type} (hM : M.A22) (h31 : M.A31) (θ : Θ) (t s : ℝ≥0) (hts : t ≤ s)
    (hsT : s ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hz : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    x - M.Lund θ t + (J s ω - J t ω - ∫ r in Icc (t : ℝ) s, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
        - M.Λ₁ * ((s : ℝ) - t) ≤
      M.fwd θ t x η Z J s ω - M.Lund θ s := by
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
  have hint : (∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) ≤
      ∫ r in Icc (t : ℝ) s, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω) := by
    refine setIntegral_mono_on hd hz measurableSet_Icc fun r hr => ?_
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2.trans hsT'⟩
    have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0.1).2 hr.1
    have hrs : r.toNNReal ≤ s := by
      rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hr.2
    exact drift_le M hM θ hr0 (hη _ htr hrs) _
  have hL := h31.Lund_lip θ t ⟨NNReal.coe_nonneg t, hts'.trans hsT'⟩ s
    ⟨NNReal.coe_nonneg s, hsT'⟩
  rw [abs_sub_comm (t : ℝ) s, abs_of_nonneg (sub_nonneg.2 hts')] at hL
  have hL' := (abs_le.1 hL).1
  unfold Model.fwd
  linarith

end Q41a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Q41c

/-- **Last step of the proof of Proposition 4.1.** For a process `J` with almost surely continuous
paths on `[t, T]` (`t < T`), the probability that `J` drops by at least `c > 0` below its value at `t`
within time `h` tends to `0` as `h → 0`. -/
theorem small_time {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (J : ℝ≥0 → Ω → ℝ) (hJm : ∀ s, AEMeasurable (J s) Q) (t T : ℝ≥0) (htT : t < T)
    (hcont : ∀ᵐ ω ∂Q, ContinuousOn (fun s => J s ω) (Icc t T)) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ≥0 => Q {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c}) (𝓝 0) (𝓝 0) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set N := {ω | ¬ ContinuousOn (fun s => J s ω) (Icc t T)} with hN
  have hN0 : Q N = 0 := by
    have := hcont; rw [ae_iff] at this; exact this
  -- measurable approximations
  set B : ℝ≥0 → Set Ω := fun r => ⋃ q ∈ D ∩ Ioo t (t + r), {ω | J q ω - J t ω < -c / 2} with hB
  have hBm : ∀ r, NullMeasurableSet (B r) Q := by
    intro r
    refine NullMeasurableSet.biUnion (hDc.mono inter_subset_left) (fun q _ => ?_)
    exact nullMeasurableSet_lt ((hJm q).sub (hJm t)) aemeasurable_const
  have hBmono : Monotone B := by
    intro r r' hrr' ω hω
    simp only [hB, mem_iUnion] at hω ⊢
    obtain ⟨q, ⟨hqD, hq1, hq2⟩, hq⟩ := hω
    exact ⟨q, ⟨hqD, hq1, lt_of_lt_of_le hq2 (add_le_add le_rfl hrr')⟩, hq⟩
  -- Step 1: the drop event is contained in `B h ∪ N` when `t + h ≤ T`
  have hsub : ∀ h : ℝ≥0, t + h ≤ T →
      {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c} ⊆ B h ∪ N := by
    intro h hh ω ⟨s, hs, hJs⟩
    by_cases hω : ω ∈ N
    · exact Or.inr hω
    left
    have hco : ContinuousOn (fun s => J s ω) (Icc t T) := by simpa [hN] using hω
    have hts : t < s := by
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · subst h1; simp only [sub_self] at hJs; linarith
      · exact h1
    have hsT : s ∈ Icc t T := ⟨hs.1, hs.2.trans hh⟩
    have hcs : ContinuousWithinAt (fun s => J s ω - J t ω) (Icc t T) s :=
      (hco s hsT).sub continuousWithinAt_const
    have hnb : {u | J u ω - J t ω < -c / 2} ∈ 𝓝[Icc t T] s :=
      hcs (Iio_mem_nhds (by linarith))
    obtain ⟨O, hO, hsO, hOsub⟩ := mem_nhdsWithin.1 hnb
    have hcl : s ∈ closure (Ioo t s) := by
      rw [closure_Ioo (ne_of_lt hts)]; exact ⟨hts.le, le_rfl⟩
    obtain ⟨u, huO, hu⟩ := mem_closure_iff.1 hcl O hO hsO
    obtain ⟨q, hqD, hqO, hq⟩ := hDd.exists_mem_open (hO.inter isOpen_Ioo) ⟨u, huO, hu⟩
    have hqI : q ∈ Icc t T := ⟨hq.1.le, (hq.2.le.trans hs.2).trans hh⟩
    have hJq : J q ω - J t ω < -c / 2 := hOsub ⟨hqO, hqI⟩
    simp only [hB, mem_iUnion]
    exact ⟨q, ⟨hqD, hq.1, lt_of_lt_of_le hq.2 hs.2⟩, hJq⟩
  -- Step 2: `⋂ B (1/(m+1)) ⊆ N`
  set r : ℕ → ℝ≥0 := fun m => 1 / ((m : ℝ≥0) + 1) with hr
  have hrpos : ∀ m, 0 < r m := fun m => by simp [hr]
  have hranti : Antitone r := by
    intro m m' hmm'
    simp only [hr]
    gcongr
  have hBr : Antitone (fun m => B (r m)) := fun m m' hmm' => hBmono (hranti hmm')
  have hinter : (⋂ m, B (r m)) ⊆ N := by
    intro ω hω
    by_contra hωN
    have hco : ContinuousOn (fun s => J s ω) (Icc t T) := by simpa [hN] using hωN
    have hct : ContinuousWithinAt (fun s => J s ω - J t ω) (Icc t T) t :=
      (hco t ⟨le_rfl, htT.le⟩).sub continuousWithinAt_const
    have hnb : {u | -c / 2 < J u ω - J t ω} ∈ 𝓝[Icc t T] t :=
      hct (Ioi_mem_nhds (by simp; linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnb
    -- pick `m` with `r m < ε` and `t + r m ≤ T`
    have hε' : (0 : ℝ≥0) < min ⟨ε, hε.le⟩ (T - t) := lt_min (by exact_mod_cast hε)
      (tsub_pos_of_lt htT)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε'
    have hmB := mem_iInter.1 hω m
    simp only [hB, mem_iUnion] at hmB
    obtain ⟨q, ⟨_, hq1, hq2⟩, hq⟩ := hmB
    have hrm : r m < min ⟨ε, hε.le⟩ (T - t) := by simpa [hr] using hm
    have hqT : q ≤ T := by
      have := lt_of_lt_of_le hrm (min_le_right _ _)
      have h2 : t + r m ≤ T := by
        have := add_le_add_left this.le t
        rwa [tsub_add_cancel_of_le htT.le, add_comm] at this
      exact (hq2.le.trans h2)
    have hqdist : dist q t < ε := by
      have h1 : r m < ⟨ε, hε.le⟩ := lt_of_lt_of_le hrm (min_le_left _ _)
      rw [NNReal.dist_eq]
      have hq1' : (t : ℝ) < q := hq1
      have hq2' : (q : ℝ) < t + r m := by exact_mod_cast hq2
      have h1' : (r m : ℝ) < ε := by exact_mod_cast h1
      rw [abs_of_pos (by linarith)]
      linarith
    have hb : -c / 2 < J q ω - J t ω := hball ⟨Metric.mem_ball.2 hqdist, ⟨hq1.le, hqT⟩⟩
    have hq' : J q ω - J t ω < -c / 2 := hq
    linarith
  have hlim : Tendsto (fun m => Q (B (r m))) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := Q) (fun m => hBm (r m)) hBr
      ⟨0, measure_ne_top _ _⟩
    rwa [measure_mono_null hinter hN0] at this
  -- Step 3: conclude
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 hlim ε hε).exists
  have hpos : (0 : ℝ≥0) < min (r m) (T - t) := lt_min (hrpos m) (tsub_pos_of_lt htT)
  filter_upwards [Iio_mem_nhds hpos] with h (hh : h < min (r m) (T - t))
  have hh1 : h ≤ r m := (le_of_lt hh).trans (min_le_left _ _)
  have hh2 : t + h ≤ T := by
    have := (le_of_lt hh).trans (min_le_right _ _)
    have := add_le_add_left this t
    rwa [tsub_add_cancel_of_le htT.le, add_comm] at this
  calc Q {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c} ≤ Q (B h ∪ N) := measure_mono (hsub h hh2)
    _ ≤ Q (B h) + Q N := measure_union_le _ _
    _ = Q (B h) := by rw [hN0, add_zero]
    _ ≤ Q (B (r m)) := measure_mono (hBmono hh1)
    _ ≤ ε := hm

end Q41c
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A bound on `∫_A Y` for all `A ∈ m` gives the same bound against every `m`-measurable weight. -/
lemma mult_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P ≤ c * ∫⁻ ω, g ω ∂P := by
  have hle : (P.withDensity Y).trim hm ≤ (c • P).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      Measure.smul_apply, smul_eq_mul]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((c • P).trim hm) := lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(c • P) := lintegral_trim hm hg
    _ = c * ∫⁻ ω, g ω ∂P := lintegral_smul_measure c g

/-- An equality `∫_A Y = P(A)` for all `A ∈ m` gives `∫ g Y = ∫ g` for every `m`-measurable `g`. -/
lemma mult_eq_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P = P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂P := by
  have heq : (P.withDensity Y).trim hm = P.trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂(P.trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂P := lintegral_trim hm hg

lemma ofReal_int_le {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  calc ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; exact max_eq_left (by positivity)

/-- The remaining energy `∫ₐᵀ |β|²` as a function of `ω`, for `a ≥ t`. -/
lemma rem_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖startAt t β (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    (Conv.prog_joint hG T).measurable.enorm.pow_const 2
  have := hj.lintegral_prod_left' (μ := volume.restrict (Icc a T))
  convert this using 1
  funext ω
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => (startAt t β (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t β (min r.toNNReal T) ω)
      (Conv.prog_joint hG T).measurable).pow_const 2
  refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma int_eq_toReal {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    ∫ r in Icc a T, (β r.toNNReal ω) ^ 2 = (∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) (path_aesm hG ha ω)]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end K2h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61a

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma mult_eq_two {P : Measure Ω} {Y1 Y2 : Ω → ℝ≥0∞} (h1 : Measurable Y1) (h2 : Measurable Y2)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y1 ω ∂P = ∫⁻ ω in A, Y2 ω ∂P) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω * Y2 ω ∂P := by
  have heq : (P.withDensity Y1).trim hm = (P.withDensity Y2).trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y1 ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y1) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h1 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y1).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y2).trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂(P.withDensity Y2) := lintegral_trim hm hg
    _ = ∫⁻ ω, g ω * Y2 ω ∂P := by
        rw [lintegral_withDensity_eq_lintegral_mul _ h2 (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]

lemma en_meas {𝓕 : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) (s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2) := by
  have hE := Conv.energy_meas hGp t s
  have heq : (fun ω => ∫ r in Icc (t : ℝ) s, (startAt t γ r.toNNReal ω) ^ 2) =
      fun ω => ∫ r in Icc (t : ℝ) s, (γ r.toNNReal ω) ^ 2 := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
    simp [startAt, this]
  rwa [heq] at hE

lemma rem_real_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫ r in Icc a T, (γ r.toNNReal ω) ^ 2) := by
  rw [show (fun ω => ∫ r in Icc a T, (γ r.toNNReal ω) ^ 2) =
    fun ω => (∫⁻ r in Icc a T, ‖γ r.toNNReal ω‖ₑ ^ 2).toReal from
    funext fun ω => K2h.int_eq_toReal hGp ha ω]
  exact (K2h.rem_meas hGp ha).ennreal_toReal

lemma split_Icc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Icc a c)) :
    ∫ r in Icc a c, f r = (∫ r in Icc a b, f r) + ∫ r in Icc b c, f r := by
  have hdisj : AEDisjoint volume (Icc a b) (Icc b c) := by
    refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact mem_singleton_iff.2 (le_antisymm hx.1.2 hx.2.1)
  rw [← Icc_union_Icc_eq_Icc hab hbc, integral_union_ae hdisj
    measurableSet_Icc.nullMeasurableSet (hf.mono_set (Icc_subset_Icc le_rfl hbc))
    (hf.mono_set (Icc_subset_Icc hab le_rfl))]

lemma sq_int_ae {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : L2F 𝓕 P T (startAt t γ)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ => (γ r.toNNReal ω) ^ 2) (Icc (t : ℝ) T) := by
  filter_upwards [Conv.energy_ae_fin hγ] with ω hω
  have hint0 := Conv.integrableOn_sq hγ.1 T (a := (t : ℝ)) t.2 ω hω
  refine hint0.congr_fun (fun r hr => ?_) measurableSet_Icc
  have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
  simp [startAt, this]

lemma path_aem {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {γ : ℝ≥0 → Ω → ℝ}
    (hGp : IsStronglyProgressive 𝓕 (startAt t γ)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEMeasurable (fun r : ℝ => ‖γ r.toNNReal ω‖ₑ ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => ‖startAt t γ (min r.toNNReal T) ω‖ₑ ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t γ (min r.toNNReal T) ω)
      (Conv.prog_joint hGp T).measurable).enorm.pow_const 2
  refine h0.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  show ‖startAt t γ (min r.toNNReal T) ω‖ₑ ^ 2 = ‖γ r.toNNReal ω‖ₑ ^ 2
  rw [Conv.min_toNNReal hr.2]
  simp only [startAt, htr, if_true]

/-- Energy bound for `α - l Z` from those of `α` and `Z`. -/
lemma bmo_comb (S : Setting Ω) (t T : ℝ≥0) (α Z : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ)
    (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hαp : IsStronglyProgressive (S.filt t) (startAt t α))
    (hZp : IsStronglyProgressive (S.filt t) (startAt t Z))
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (2 * Ka + 2 * l ^ 2 * Kz) * S.P A := by
  intro s hts hsT A hA
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  set a2 : ℝ≥0∞ := ENNReal.ofReal 2 with ha2
  set b2 : ℝ≥0∞ := ENNReal.ofReal (2 * l ^ 2) with hb2
  have hpt : ∀ ω, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ≤
      a2 * (∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) +
        b2 * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
    intro ω
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((path_aem hαp hts' ω).const_mul _)]
    refine lintegral_mono fun r => ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [sq_abs]
    nlinarith [sq_nonneg (α r.toNNReal ω + l * Z r.toNNReal ω)]
  have hmα : Measurable (fun ω => ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) :=
    K2h.rem_meas hαp hts'
  calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω - l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
      ≤ ∫⁻ ω in A, (a2 * (∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2) +
          b2 * ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2) ∂S.P := lintegral_mono hpt
    _ = a2 * (∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) +
          b2 * ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
        rw [lintegral_add_left (hmα.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ a2 * (ENNReal.ofReal Ka * S.P A) + b2 * (ENNReal.ofReal Kz * S.P A) := by
        gcongr
        · exact hα s hts hsT A hA
        · exact hZ s hts hsT A hA
    _ = ENNReal.ofReal (2 * Ka + 2 * l ^ 2 * Kz) * S.P A := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ha2, hb2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Supermartingale property, under the Girsanov measure `dQ = 𝓔^α_T dP`, of
`exp(-l(J_u - J_s) + l ∫ₛᵘ g)` when `l g ≤ ½α² - ½(α - l Z)²`:
`E^Q[1_B exp(-l(J_u-J_s) + l∫ₛᵘ g)] ≤ Q(B)` for `B ∈ 𝓕ᵗₛ`. -/
theorem super (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (s u : ℝ≥0) (hts : t ≤ s) (hsu : s ≤ u) (huT : u ≤ T)
    (B : Set Ω) (hB : MeasurableSet[S.filt t s] B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω))
        ∂S.P ≤
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by
  classical
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  set β : ℝ≥0 → Ω → ℝ := fun r ω => α r ω - l * Z r ω with hβdef
  set K : ℝ≥0 → Ω → ℝ := fun r ω => I r ω + (-l) * J r ω with hKdef
  have hK : IsItoIntegral 𝓕 P T S.B (startAt t β) K := by
    have h := Peng1990.SMP.ito_add (fun r => S.meas r) hI (Peng1990.SMP.ito_smul hJ (-l))
    have heq : startAt t β = fun r ω => startAt t α r ω + (-l) * startAt t Z r ω := by
      funext r ω; simp only [startAt, hβdef]; split_ifs <;> ring
    rw [heq]; exact h
  have hαp : IsStronglyProgressive 𝓕 (startAt t α) := hI.1.1
  have hβp : IsStronglyProgressive 𝓕 (startAt t β) := hK.1.1
  have hβ := bmo_comb S t T α Z Ka Kz l hKa hKz hαp hJ.1.1 hα hZ
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have huT' : (u : ℝ) ≤ T := by exact_mod_cast huT
  have htu : t ≤ u := hts.trans hsu
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  have hIm : ∀ v, Measurable[𝓕 v] (I v) := fun v => (hI.2.1 v).measurable
  have hJm : ∀ v, Measurable[𝓕 v] (J v) := fun v => (hJ.2.1 v).measurable
  have hBm : MeasurableSet B := (𝓕.le s) _ hB
  -- the pieces
  set Aa : ℝ → ℝ → Ω → ℝ := fun x y ω => ∫ r in Icc x y, (α r.toNNReal ω) ^ 2 with hAa
  set Bb : ℝ → ℝ → Ω → ℝ := fun x y ω => ∫ r in Icc x y, (β r.toNNReal ω) ^ 2 with hBb
  set ex2 : Ω → ℝ := fun ω => I s ω - I t ω - (1 / 2) * Aa t s ω -
      (K s ω - K t ω - (1 / 2) * Bb t s ω) with hex2
  set w2 : Ω → ℝ≥0∞ := B.indicator (fun ω => ENNReal.ofReal (Real.exp (ex2 ω))) with hw2
  set Dβu : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (K u ω - K t ω - (1 / 2) * Bb t u ω))
    with hDβu
  set Dβs : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (K s ω - K t ω - (1 / 2) * Bb t s ω))
    with hDβs
  set Yu : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (I T ω - I u ω - (1 / 2) * Aa u T ω))
    with hYu
  set Dαs : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (I s ω - I t ω - (1 / 2) * Aa t s ω))
    with hDαs
  -- measurability
  have hAs : Measurable[𝓕 s] (Aa t s) := (en_meas hαp s).measurable
  have hBs : Measurable[𝓕 s] (Bb t s) := (en_meas hβp s).measurable
  have hBu : Measurable[𝓕 u] (Bb t u) := (en_meas hβp u).measurable
  have hKm : ∀ v, Measurable[𝓕 v] (K v) := fun v => (hK.2.1 v).measurable
  have hex2m : Measurable[𝓕 s] ex2 :=
    (((hIm s).sub ((hIm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hAs)).sub
      (((hKm s).sub ((hKm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hBs))
  have hw2m : Measurable[𝓕 s] w2 :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hex2m)).indicator hB
  have hDβum : Measurable[𝓕 u] Dβu := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((hKm u).sub ((hKm t).mono (𝓕.mono htu) le_rfl)).sub (measurable_const.mul hBu)))
  have hDβsm : Measurable[𝓕 s] Dβs := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((hKm s).sub ((hKm t).mono (𝓕.mono hts) le_rfl)).sub (measurable_const.mul hBs)))
  have hYum : Measurable Yu := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((hIm T).mono (𝓕.le T) le_rfl).sub ((hIm u).mono (𝓕.le u) le_rfl)).sub
      (measurable_const.mul (rem_real_meas hαp htu'))))
  have hw1m : Measurable[𝓕 u] (fun ω => w2 ω * Dβu ω) :=
    (hw2m.mono (𝓕.mono hsu) le_rfl).mul hDβum
  -- step 1: pathwise bound
  have hpath : ∀ᵐ ω ∂P, B.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω)))
        ω ≤ w2 ω * Dβu ω * Yu ω := by
    filter_upwards [sq_int_ae hI.1, sq_int_ae hK.1, hgi] with ω hαi hβi hgω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω, hw2, indicator_of_mem hω]
      have h1 := split_Icc hts' (hsu'.trans huT') hαi
      have h2 := split_Icc hsu' huT' (hαi.mono_set (Icc_subset_Icc hts' le_rfl))
      have h3 := split_Icc hts' hsu' (hβi.mono_set (Icc_subset_Icc le_rfl huT'))
      have hsub : Icc (s : ℝ) u ⊆ Icc (t : ℝ) T := Icc_subset_Icc hts' huT'
      have h4 : ∫ r in Icc (s : ℝ) u, l * g r.toNNReal ω ≤
          ∫ r in Icc (s : ℝ) u, ((1 / 2) * (α r.toNNReal ω) ^ 2 -
            (1 / 2) * (β r.toNNReal ω) ^ 2) := by
        refine setIntegral_mono_on ((hgω.mono_set hsub).const_mul l)
          (((hαi.mono_set hsub).const_mul _).sub ((hβi.mono_set hsub).const_mul _))
          measurableSet_Icc fun r hr => ?_
        have hr0 : (0 : ℝ) ≤ r := le_trans s.2 hr.1
        have h1r : t ≤ r.toNNReal :=
          (Real.le_toNNReal_iff_coe_le hr0).2 (le_trans hts' hr.1)
        have h2r : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (le_trans hr.2 huT')
        exact hg _ h1r h2r ω
      rw [integral_const_mul, integral_sub ((hαi.mono_set hsub).const_mul _)
        ((hβi.mono_set hsub).const_mul _), integral_const_mul, integral_const_mul] at h4
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      simp only [hex2, hKdef, hAa, hBb] at h1 h2 h3 ⊢
      linarith
    · rw [indicator_of_notMem hω]; exact bot_le
  -- step 2: remove the factor on `[u, T]`
  have hstep2 : ∫⁻ ω, (w2 ω * Dβu ω) * Yu ω ∂P = ∫⁻ ω, w2 ω * Dβu ω ∂P :=
    K2h.mult_eq_of_set hYum (𝓕.le u) (fun A hA =>
      DynPrincipalAgent.HJB.exp_bmo_cond_unit_mean S t T ht α I Ka hα hI u htu huT A hA) hw1m
  -- step 3: the martingale property of the `β`-exponential between `s` and `u`
  have hstep3 : ∫⁻ ω, w2 ω * Dβu ω ∂P = ∫⁻ ω, w2 ω * Dβs ω ∂P := by
    refine mult_eq_two (hDβum.mono (𝓕.le u) le_rfl) (hDβsm.mono (𝓕.le s) le_rfl) (𝓕.le s)
      (fun A hA => ?_) hw2m
    have hu := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β K _ hβ hK u htu huT A
      ((𝓕.mono hsu) _ hA)
    have hs := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β K _ hβ hK s hts (hsu.trans huT) A hA
    exact hu.symm.trans hs
  -- step 4: back to `Q(B)`
  have hstep4 : ∫⁻ ω, w2 ω * Dβs ω ∂P = ∫⁻ ω in B, Dαs ω ∂P := by
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ B
    · rw [hw2, indicator_of_mem hω, indicator_of_mem hω, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      simp only [hex2, hDαs]; congr 2; ring
    · rw [hw2, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hstep5 := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht α I Ka hα hI s hts (hsu.trans huT) B hB
  rw [← lintegral_indicator hBm]
  calc _ ≤ ∫⁻ ω, w2 ω * Dβu ω * Yu ω ∂P := lintegral_mono_ae hpath
    _ = ∫⁻ ω in B, Dαs ω ∂P := by rw [hstep2, hstep3, hstep4]
    _ = _ := hstep5.symm

end Q61a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q41e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- (4.12) for the modified payment (4.11): for `s ∈ [t, T]`,
`𝒳ⁿ_s = 𝒳^δ_s − δ + n · |[t, s] ∩ [t, t + δ/n)|`. -/
lemma fwd_shift (hM : M.A22) {Ω : Type} (t : ℝ≥0) (x δ n : ℝ) (hn : 0 ≤ n)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → η r ω ≤ M.C₀) (s : ℝ≥0) (hsT : s ≤ M.T)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s)) :
    M.fwd θ t x (Q71e.shiftEta M θ t δ n η) Z J s ω =
      M.fwd θ t (x + δ) η Z J s ω - δ +
        volume.real (Icc (t : ℝ) s ∩ Ico (t : ℝ) (t + δ / n)) * n := by
  set t' : ℝ := t + δ / n with ht'
  set ηn := Q71e.shiftEta M θ t δ n η with hηn
  have hy : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → M.f θ r (η r ω) - n ≤ M.f θ r M.C₀ := by
    intro r htr hrT
    have hr : (r : ℝ) ∈ Icc (0:ℝ) M.T := ⟨NNReal.coe_nonneg r, by exact_mod_cast hrT⟩
    have := (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 (hη r htr hrT))
      (mem_Iic.2 le_rfl) (hη r htr hrT)
    linarith
  have hcongr : ∀ r ∈ Icc (t : ℝ) s, M.drift θ ηn Z ω r =
      M.drift θ η Z ω r - (Ico (t : ℝ) t').indicator (fun _ => n) r := by
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr.1
    have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
    have htr : t ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, hrc]; exact hr.1
    have hrT : r.toNNReal ≤ M.T := by
      rw [← NNReal.coe_le_coe, hrc]; exact hr.2.trans (by exact_mod_cast hsT)
    have hrm : (r : ℝ) ∈ Icc (0:ℝ) M.T := ⟨hr0, hr.2.trans (by exact_mod_cast hsT)⟩
    by_cases hlt : r < t'
    · have hlt' : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := ⟨htr, by
        rw [hrc]; exact hlt⟩
      simp only [Model.drift, ηn, Q71e.shiftEta, if_pos hlt',
        indicator_of_mem (show r ∈ Ico (t : ℝ) t' from ⟨hr.1, hlt⟩)]
      have hspec := (L34.If_spec M hM θ (s := ((r.toNNReal : ℝ≥0) : ℝ)) (by rw [hrc]; exact hrm)
        (hy _ htr hrT)).2
      rw [hrc] at hspec ⊢
      rw [hspec]
      ring
    · have hlt' : ¬ (t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n) := by
        rw [hrc]; exact fun h => hlt h.2
      simp only [Model.drift, ηn, Q71e.shiftEta, if_neg hlt',
        indicator_of_notMem (show r ∉ Ico (t : ℝ) t' from fun h => hlt h.2)]
      ring
  have hI1 : ∫ r in Icc (t : ℝ) s, M.drift θ ηn Z ω r =
      (∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) -
        volume.real (Icc (t : ℝ) s ∩ Ico (t : ℝ) t') * n := by
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      integral_sub hint ((integrableOn_const measure_Icc_lt_top.ne (C := n)).indicator
        measurableSet_Ico),
      setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
  simp only [Model.fwd, hI1]
  ring

/-- Consequences of (4.12): `𝒳ⁿ ≤ 𝒳^δ` on `[t, T]`, with equality from `t + δ/n` on. -/
lemma fwd_shift_le (hM : M.A22) {Ω : Type} (t : ℝ≥0) (x δ n : ℝ) (hn : 0 < n) (hδ : 0 ≤ δ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → η r ω ≤ M.C₀) (s : ℝ≥0) (hsT : s ≤ M.T)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s)) :
    M.fwd θ t x (Q71e.shiftEta M θ t δ n η) Z J s ω ≤ M.fwd θ t (x + δ) η Z J s ω ∧
      ((t : ℝ) + δ / n ≤ s →
        M.fwd θ t x (Q71e.shiftEta M θ t δ n η) Z J s ω = M.fwd θ t (x + δ) η Z J s ω) := by
  rw [fwd_shift M θ hM t x δ n hn.le η Z J ω hη s hsT hint]
  have hdn : 0 ≤ δ / n := div_nonneg hδ hn.le
  have h2 : volume.real (Ico (t : ℝ) (t + δ / n)) = δ / n := by
    rw [Real.volume_real_Ico_of_le (by linarith)]; ring
  constructor
  · have h1 : volume.real (Icc (t : ℝ) s ∩ Ico (t : ℝ) (t + δ / n)) ≤
        volume.real (Ico (t : ℝ) (t + δ / n)) :=
      measureReal_mono inter_subset_right measure_Ico_lt_top.ne
    have : volume.real (Icc (t : ℝ) s ∩ Ico (t : ℝ) (t + δ / n)) * n ≤ δ := by
      calc _ ≤ δ / n * n := mul_le_mul_of_nonneg_right (h1.trans h2.le) hn.le
        _ = δ := div_mul_cancel₀ δ hn.ne'
    linarith
  · intro hs
    have : Icc (t : ℝ) s ∩ Ico (t : ℝ) (t + δ / n) = Ico (t : ℝ) (t + δ / n) := by
      refine inter_eq_right.2 fun r hr => ⟨hr.1, (le_of_lt hr.2).trans hs⟩
    rw [this, h2, div_mul_cancel₀ δ hn.ne']
    ring

/-- Proof of Proposition 4.1: `τ^{θ;t,x,ηⁿ,Z} = τ^δ` on `{τ^{θ;t,x,ηⁿ,Z} ≥ t + δ/n}` (with the
modified payment (4.11)). -/
lemma hit_eq (hM : M.A22) {Ω : Type} (t : ℝ≥0) (x δ n : ℝ) (hn : 0 < n) (hδ : 0 ≤ δ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → η r ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T))
    (tn : ℝ≥0) (htn : (tn : ℝ) = t + δ / n) (htnT : tn ≤ M.T)
    (hge : tn ≤ M.hitTime θ t x (Q71e.shiftEta M θ t δ n η) Z J ω) :
    M.hitTime θ t x (Q71e.shiftEta M θ t δ n η) Z J ω = M.hitTime θ t (x + δ) η Z J ω := by
  have hfw := fun s (hsT : s ≤ M.T) => fwd_shift_le M θ hM t x δ n hn hδ η Z J ω hη s hsT
    (hint.mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast hsT)))
  unfold Model.hitTime at hge ⊢
  have key : ∀ i ≤ M.T,
      hittingBtwn (fun s ω => M.fwd θ t x (Q71e.shiftEta M θ t δ n η) Z J s ω - M.Lund θ s)
        (Iic 0) t M.T ω < i ↔
      hittingBtwn (fun s ω => M.fwd θ t (x + δ) η Z J s ω - M.Lund θ s) (Iic 0) t M.T ω < i := by
    intro i hi
    rw [hittingBtwn_lt_iff i hi, hittingBtwn_lt_iff i hi]
    constructor
    · rintro ⟨j, hj, hjv⟩
      have hjT : j ≤ M.T := (le_of_lt hj.2).trans hi
      have hjt : tn ≤ j := by
        by_contra hlt
        push Not at hlt
        have : hittingBtwn (fun s ω => M.fwd θ t x (Q71e.shiftEta M θ t δ n η) Z J s ω -
            M.Lund θ s) (Iic 0) t M.T ω < tn :=
          (hittingBtwn_lt_iff tn htnT).2 ⟨j, ⟨hj.1, hlt⟩, hjv⟩
        exact absurd hge (not_le.2 this)
      refine ⟨j, hj, ?_⟩
      have := (hfw j hjT).2 (by rw [← htn]; exact_mod_cast hjt)
      simp only [mem_Iic] at hjv ⊢
      linarith
    · rintro ⟨j, hj, hjv⟩
      have hjT : j ≤ M.T := (le_of_lt hj.2).trans hi
      refine ⟨j, hj, ?_⟩
      have := (hfw j hjT).1
      simp only [mem_Iic] at hjv ⊢
      linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl _ ((key _ (hittingBtwn_le ω)).1 h)
  · exact lt_irrefl _ ((key _ (hittingBtwn_le ω)).2 h)

/-- Measurability of a payoff integrated up to a random time: if the integrand agrees on `[a, T]`
with a jointly measurable function and `τ ≤ T` is a random variable, then
`ω ↦ ∫_a^{τ(ω)} f(r, ω) dr` is a.e. strongly measurable. -/
lemma stop_aesm {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) (a T : ℝ) (F : ℝ × Ω → ℝ)
    (hF : StronglyMeasurable F) (τ : Ω → ℝ≥0) (hτ : AEMeasurable τ Q)
    (hτT : ∀ ω, (τ ω : ℝ) ≤ T) (f : ℝ → Ω → ℝ) (hfF : ∀ ω, ∀ r ∈ Icc a T, f r ω = F (r, ω)) :
    AEStronglyMeasurable (fun ω => ∫ r in Icc a (τ ω : ℝ), f r ω) Q := by
  obtain ⟨τ', hτ'm, hτe⟩ := hτ
  have hH : StronglyMeasurable (fun p : ℝ × Ω => if p.1 ≤ (τ' p.2 : ℝ) then F p else 0) :=
    StronglyMeasurable.ite (measurableSet_le measurable_fst
      (measurable_coe_nnreal_real.comp (hτ'm.comp measurable_snd))) hF stronglyMeasurable_const
  have h2 := hH.integral_prod_left' (μ := volume.restrict (Icc a T))
  refine h2.aestronglyMeasurable.congr ?_
  filter_upwards [hτe] with ω hω
  have hfun : (fun r : ℝ => if r ≤ (τ' ω : ℝ) then F (r, ω) else 0) =
      (Iic (τ' ω : ℝ)).indicator (fun r => F (r, ω)) := by
    funext r; simp only [indicator, mem_Iic]
  show (∫ r in Icc a T, (fun r : ℝ => if r ≤ (τ' ω : ℝ) then F (r, ω) else 0) r) = _
  rw [hfun, setIntegral_indicator measurableSet_Iic, ← hω]
  have hset : Icc a T ∩ Iic (τ ω : ℝ) = Icc a (τ ω : ℝ) := by
    ext r; simp only [mem_inter_iff, mem_Icc, mem_Iic]; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans (hτT ω)⟩, h3⟩
  rw [hset]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  exact (hfF ω r ⟨hr.1, hr.2.trans (hτT ω)⟩).symm

/-- The jointly measurable version of `(r, ω) ↦ I^h(θ; r, Z_r) − η_r` (time clamped to `[0, T]`). -/
lemma joint_meas (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (η Z : ℝ≥0 → Ω → ℝ) (hη : IsStronglyProgressive 𝓕 η) (hZ : IsStronglyProgressive 𝓕 Z) :
    StronglyMeasurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2) - η (min p.1.toNNReal M.T) p.2) ∧
    StronglyMeasurable (fun p : ℝ × Ω =>
      Z (min p.1.toNNReal M.T) p.2 * M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)) := by
  have hIh := Q61h.Ih_meas M θ hM
  have hZj := (Conv.prog_joint hZ M.T).measurable
  have hηj := (Conv.prog_joint hη M.T).measurable
  have hI : Measurable (fun p : ℝ × Ω =>
      M.Ih θ (Q61h.clampT M p.1) (Z (min p.1.toNNReal M.T) p.2)) :=
    hIh.comp (measurable_fst.prodMk hZj)
  exact ⟨(hI.sub hηj).stronglyMeasurable, (hZj.mul hI).stronglyMeasurable⟩

lemma joint_eq {Ω : Type} (Z η : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω) - η (min r.toNNReal M.T) ω =
      M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω ∧
    Z (min r.toNNReal M.T) ω * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω) =
      Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω) := by
  simp only [Conv.min_toNNReal hr.2, Q61h.clampT_eq M hr, and_self]

/-- Pathwise comparison of the payoffs in the proof of Proposition 4.1. If the reward rate `A` of
the original contract is dominated by the rate `Aⁿ` of the modified one, then
`P − Pⁿ ≤ 2 ∫_t^T |A| + 2K` always, and `P − Pⁿ ≤ 0` when the two quitting times agree. -/
lemma pay_bound (a : ℝ) (T : ℝ≥0) (A An : ℝ → ℝ) (hA : IntegrableOn A (Icc a T))
    (hAn : IntegrableOn An (Icc a T)) (hle : ∀ r ∈ Icc a (T : ℝ), A r ≤ An r)
    (g : ℝ → ℝ) (K : ℝ) (hK : ∀ s, |g s| ≤ K) (τ τn : ℝ≥0) (hτ : τ ≤ T) (hτn : τn ≤ T) :
    ((∫ r in Icc a (τ : ℝ), A r) + (if τ < T then g τ else 0)) -
        ((∫ r in Icc a (τn : ℝ), An r) + (if τn < T then g τn else 0)) ≤
      2 * (∫ r in Icc a (T : ℝ), |A r|) + 2 * K ∧
    (τn = τ → ((∫ r in Icc a (τ : ℝ), A r) + (if τ < T then g τ else 0)) -
        ((∫ r in Icc a (τn : ℝ), An r) + (if τn < T then g τn else 0)) ≤ 0) := by
  have hIa : ∀ s : ℝ≥0, s ≤ T → |∫ r in Icc a (s : ℝ), A r| ≤ ∫ r in Icc a (T : ℝ), |A r| := by
    intro s hs
    refine (norm_integral_le_integral_norm (f := A) (μ := volume.restrict (Icc a (s : ℝ)))).trans ?_
    simp only [Real.norm_eq_abs]
    refine setIntegral_mono_set hA.abs (Eventually.of_forall fun r => abs_nonneg _) ?_
    exact Eventually.of_forall (Icc_subset_Icc le_rfl (by exact_mod_cast hs))
  have hg : ∀ s : ℝ≥0, |(if s < T then g s else 0)| ≤ K := by
    intro s; split_ifs
    · exact hK _
    · simpa using (abs_nonneg _).trans (hK 0)
  have hmono : ∀ s : ℝ≥0, s ≤ T → ∫ r in Icc a (s : ℝ), A r ≤ ∫ r in Icc a (s : ℝ), An r := by
    intro s hs
    have hsub : Icc a (s : ℝ) ⊆ Icc a (T : ℝ) := Icc_subset_Icc le_rfl (by exact_mod_cast hs)
    exact setIntegral_mono_on (hA.mono_set hsub) (hAn.mono_set hsub) measurableSet_Icc
      fun r hr => hle r (hsub hr)
  constructor
  · have h1 := abs_le.1 (hIa τ hτ)
    have h2 := abs_le.1 (hIa τn hτn)
    have h3 := abs_le.1 (hg τ)
    have h4 := abs_le.1 (hg τn)
    have h5 := hmono τn hτn
    linarith
  · rintro rfl
    have h5 := hmono τn hτn
    linarith

/-- Proof of Proposition 4.1 (p. 21): if the agent under the modified contract quits before
`t + h`, the martingale part `J_s − ∫_t^s Z_r I^h(θ; r, Z_r) dr` has dropped by `c` on `[t, t+h]`,
provided `2c = x − L̲^θ_t` and `|Λ₁| h ≤ c`. -/
lemma incl (hM : M.A22) (h31 : M.A31) {Ω : Type} (u : ℝ≥0) (x : ℝ) (ηn Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hηn : ∀ r : ℝ≥0, u ≤ r → r ≤ M.T → ηn r ω ≤ M.C₀)
    (hd : IntegrableOn (M.drift θ ηn Z ω) (Icc (u : ℝ) M.T))
    (hz : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω)) (Icc (u : ℝ) M.T))
    (h : ℝ≥0) (huh : u + h ≤ M.T) (c : ℝ) (hc : 2 * c = x - M.Lund θ u)
    (hΛ : |M.Λ₁| * h ≤ c) (hlt : M.hitTime θ u x ηn Z J ω < u + h) :
    ∃ s ∈ Icc u (u + h),
      (J s ω - ∫ r in Icc (u : ℝ) s, Z (min r.toNNReal M.T) ω *
          M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω)) -
        (J u ω - ∫ r in Icc (u : ℝ) u, Z (min r.toNNReal M.T) ω *
          M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω)) ≤ -c := by
  unfold Model.hitTime at hlt
  obtain ⟨j, hj, hjv⟩ := (hittingBtwn_lt_iff (u + h) huh).1 hlt
  have hjT : j ≤ M.T := (le_of_lt hj.2).trans huh
  have hjT' : (j : ℝ) ≤ M.T := by exact_mod_cast hjT
  have hsub : Icc (u : ℝ) j ⊆ Icc (u : ℝ) M.T := Icc_subset_Icc le_rfl hjT'
  have hfl := Q41a.fwd_lower M hM h31 θ u j hj.1 hjT x ηn Z J ω
    (fun r h1 h2 => hηn r h1 (h2.trans hjT)) (hd.mono_set hsub) (hz.mono_set hsub)
  have hI : ∫ r in Icc (u : ℝ) j, Z (min r.toNNReal M.T) ω *
          M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω) =
      ∫ r in Icc (u : ℝ) j, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω) := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    exact (joint_eq M θ Z Z ω ⟨(NNReal.coe_nonneg u).trans hr.1, hr.2.trans hjT'⟩).2
  have h0 : ∫ r in Icc (u : ℝ) u, Z (min r.toNNReal M.T) ω *
          M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω) = 0 := by
    simp [Icc_self]
  refine ⟨j, ⟨hj.1, le_of_lt hj.2⟩, ?_⟩
  rw [hI, h0]
  simp only [mem_Iic] at hjv
  have hju : (j : ℝ) - u ≤ h := by
    have : (j : ℝ) < u + h := by exact_mod_cast hj.2
    linarith
  have hju0 : 0 ≤ (j : ℝ) - u := by have : (u : ℝ) ≤ j := by exact_mod_cast hj.1
                                    linarith
  have hΛ' : M.Λ₁ * ((j : ℝ) - u) ≤ c := by
    calc M.Λ₁ * ((j : ℝ) - u) ≤ |M.Λ₁| * ((j : ℝ) - u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hju0
      _ ≤ |M.Λ₁| * h := mul_le_mul_of_nonneg_left hju (abs_nonneg _)
      _ ≤ c := hΛ
  linarith

lemma hit_le_T {Ω : Type} (t : ℝ≥0) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    M.hitTime θ t x η Z J ω ≤ M.T := hittingBtwn_le ω

lemma mem_aux {u T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (u : ℝ) T) :
    u ≤ r.toNNReal ∧ r.toNNReal ≤ T ∧ r ∈ Icc (0:ℝ) T := by
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg u).trans hr.1
  exact ⟨(Real.le_toNNReal_iff_coe_le hr0).2 hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2, hr0, hr.2⟩

lemma stop_abs_le (a : ℝ) (T : ℝ≥0) (A : ℝ → ℝ) (hA : IntegrableOn A (Icc a T)) (s : ℝ≥0)
    (hs : s ≤ T) : |∫ r in Icc a (s : ℝ), A r| ≤ ∫ r in Icc a (T : ℝ), |A r| := by
  refine (norm_integral_le_integral_norm (f := A) (μ := volume.restrict (Icc a (s : ℝ)))).trans ?_
  simp only [Real.norm_eq_abs]
  refine setIntegral_mono_set hA.abs (Eventually.of_forall fun r => abs_nonneg _) ?_
  exact Eventually.of_forall (Icc_subset_Icc le_rfl (by exact_mod_cast hs))

/-- **Proposition 4.1** (monotonicity in `x`), for a bounded measurable new-hire value `g`
(with `g = ū₀` this is the value `u₁`): under the a priori estimate (2.20) in the form
`E^{θ,Z}[∫_t^T |Z_r| dr] < ∞` for the contracts `(η, Z) ∈ 𝒜^θ_{t,x+δ}`,
`u_g(θ; t, x + δ) ≤ u_g(θ; t, x)` for `L̲^θ_t < x` and `δ > 0`. -/
theorem antitone (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (hgm : Measurable g) (K : ℝ) (hK : ∀ s, |g s| ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) (x δ : ℝ) (hx : M.Lund θ t < x) (hδ : 0 < δ)
    (hZQ : ∀ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t.toNNReal (x + δ) η Z J →
      IsItoIntegral (S.filt t.toNNReal) S.P M.T S.B
        (startAt t.toNNReal (M.alpha (fun _ _ => θ) Z)) I →
      Integrable (fun ω => ∫ r in Icc t M.T, |Z r.toNNReal ω|)
        (M.girsanov S t.toNNReal (M.alpha (fun _ _ => θ) Z) I))
    (hne : (M.valSetWith S g θ t.toNNReal (x + δ)).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal x)) :
    M.uWith S g θ t (x + δ) ≤ M.uWith S g θ t x := by
  have hA22 := hM.a22
  have h31 := hM.a31
  have hut : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  have hZQ1 : ∀ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t.toNNReal (x + δ) η Z J →
      IsItoIntegral (S.filt t.toNNReal) S.P M.T S.B
        (startAt t.toNNReal (M.alpha (fun _ _ => θ) Z)) I →
      Integrable (fun ω => ∫ r in Icc ((t.toNNReal : ℝ≥0) : ℝ) M.T, |Z r.toNNReal ω|)
        (M.girsanov S t.toNNReal (M.alpha (fun _ _ => θ) Z) I) := by
    rw [hut]; exact hZQ
  have hxu : M.Lund θ ((t.toNNReal : ℝ≥0) : ℝ) < x := by rw [hut]; exact hx
  clear hZQ hx
  set u : ℝ≥0 := t.toNNReal with hu
  have huT : u < M.T := by rw [← NNReal.coe_lt_coe, hut]; exact htT
  have huT' : (u : ℝ) ≤ M.T := by exact_mod_cast huT.le
  show sSup (M.valSetWith S g θ u (x + δ)) ≤ sSup (M.valSetWith S g θ u x)
  refine csSup_le hne ?_
  rintro v ⟨η, Z, J, I, hA, hI, hint, hInt, rfl⟩
  have hZQ' := hZQ1 η Z J I hA hI
  have := S.isProb
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJito, hJc⟩, hdr⟩ := id hA
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, u ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt u s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, u ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hA22 ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S u (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S u M.T huT.le Z _ J I K' hZK hαZ hJito hI).1
  have hac : M.girsanov S u (M.alpha (fun _ _ => θ) Z) I ≪ S.P :=
    withDensity_absolutelyContinuous _ _
  set Q := M.girsanov S u (M.alpha (fun _ _ => θ) Z) I with hQ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hΛ0 := L34.Λ₀_pos M hA22
  set Kb : ℝ := |Kη| + |M.C₀| with hKb
  have hηabs : ∀ r : ℝ≥0, u ≤ r → r ≤ M.T → ∀ ω, |η r ω| ≤ Kb := by
    intro r h1 h2 ω
    have h3 := hηb r h1 h2 ω
    rw [abs_le, hKb]; constructor <;> linarith [le_abs_self Kη, neg_abs_le Kη, le_abs_self M.C₀,
      neg_abs_le M.C₀, abs_nonneg Kη, abs_nonneg M.C₀]
  obtain ⟨hF, hFz⟩ := joint_meas M θ hA22 η Z hηp hZp
  -- pathwise integrability of `|Z|` and of `Z I^h(Z)`
  have hZint : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => |Z r.toNNReal ω|) (Icc (u : ℝ) M.T) ∧
      IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
        (Icc (u : ℝ) M.T) := by
    filter_upwards [Q61a.sq_int_ae hJito.1] with ω hω
    have hZa := Q71f.path_aesm hZp M.T u ω
    constructor
    · refine Integrable.mono' ((integrableOn_const measure_Icc_lt_top.ne (C := (1:ℝ))).add hω)
        hZa.norm (Eventually.of_forall fun r => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply, abs_abs]
      nlinarith [sq_abs (Z r.toNNReal ω), abs_nonneg (Z r.toNNReal ω),
        sq_nonneg (|Z r.toNNReal ω| - 1)]
    · have hm : AEStronglyMeasurable (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
          (volume.restrict (Icc (u : ℝ) M.T)) := by
        refine (hFz.comp_measurable (measurable_id.prodMk (measurable_const (a := ω)))
          ).aestronglyMeasurable.congr ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun r hr => (joint_eq M θ Z Z ω (mem_aux hr).2.2).2
      refine Integrable.mono' (hω.const_mul M.Λ₀) hm ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun r hr => ?_
      have hb := L25.Ih_bound M θ hA22 (mem_aux hr).2.2 (Z r.toNNReal ω)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Z r.toNNReal ω| * |M.Ih θ r (Z r.toNNReal ω)| ≤ |Z r.toNNReal ω| *
            (M.Λ₀ * |Z r.toNNReal ω|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = M.Λ₀ * (Z r.toNNReal ω) ^ 2 := by rw [← sq_abs (Z r.toNNReal ω)]; ring
  have hsec : ∀ ω : Ω, Measurable (fun r : ℝ => ((r, ω) : ℝ × Ω)) := fun ω =>
    measurable_id.prodMk (measurable_const (a := ω))
  -- the dominating variable `Y = ∫_t^T |I^h(θ; r, Z_r) − η_r| dr`
  set Y : Ω → ℝ := fun ω => ∫ r in Icc (u : ℝ) M.T,
    |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| with hYdef
  have hYm : AEStronglyMeasurable Y Q := by
    have h := stop_aesm Q (u : ℝ) M.T (fun p => |M.Ih θ (Q61h.clampT M p.1)
        (Z (min p.1.toNNReal M.T) p.2) - η (min p.1.toNNReal M.T) p.2|)
      (continuous_abs.measurable.comp hF.measurable).stronglyMeasurable (fun _ => M.T)
      aemeasurable_const (fun _ => le_rfl)
      (fun r ω => |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|)
      (fun ω r hr => by rw [(joint_eq M θ Z η ω (mem_aux hr).2.2).1])
    exact h
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω =>
    setIntegral_nonneg measurableSet_Icc fun r _ => abs_nonneg _
  have hYle : ∀ᵐ ω ∂Q, ‖Y ω‖ ≤ M.Λ₀ * (∫ r in Icc (u : ℝ) M.T, |Z r.toNNReal ω|) +
      Kb * ((M.T : ℝ) - u) := by
    filter_upwards [hac.ae_le hZint] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 ω)]
    have hgi : IntegrableOn (fun r : ℝ => M.Λ₀ * |Z r.toNNReal ω| + Kb) (Icc (u : ℝ) M.T) :=
      (hω.1.const_mul M.Λ₀).add (integrableOn_const measure_Icc_lt_top.ne)
    calc Y ω ≤ ∫ r in Icc (u : ℝ) M.T, (M.Λ₀ * |Z r.toNNReal ω| + Kb) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun r => abs_nonneg _) hgi ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          refine Eventually.of_forall fun r hr => ?_
          have hm := mem_aux hr
          have hb := L25.Ih_bound M θ hA22 hm.2.2 (Z r.toNNReal ω)
          have hη' := hηabs _ hm.1 hm.2.1 ω
          calc |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
                |M.Ih θ r (Z r.toNNReal ω)| + |η r.toNNReal ω| := abs_sub _ _
            _ ≤ _ := add_le_add hb hη'
      _ = M.Λ₀ * (∫ r in Icc (u : ℝ) M.T, |Z r.toNNReal ω|) + Kb * ((M.T : ℝ) - u) := by
          rw [integral_add (hω.1.const_mul M.Λ₀) (integrableOn_const measure_Icc_lt_top.ne),
            integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le huT', smul_eq_mul]
          ring
  have hYi : Integrable Y Q :=
    Integrable.mono' ((hZQ'.const_mul M.Λ₀).add (integrable_const _)) hYm hYle
  set W : Ω → ℝ := fun ω => 2 * Y ω + 2 * K with hWdef
  have hW : Integrable W Q := (hYi.const_mul 2).add (integrable_const _)
  -- the martingale part `M_s = J_s − ∫_t^s Z_r I^h(θ; r, Z_r) dr`
  set Mt : ℝ≥0 → Ω → ℝ := fun s ω => J s ω - ∫ r in Icc (u : ℝ) s,
    Z (min r.toNNReal M.T) ω * M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω) with hMt
  have hMm : ∀ s, AEMeasurable (Mt s) Q := by
    intro s
    have hJs : Measurable (J s) := ((hJito.2.1 s).mono ((S.filt u).le s)).measurable
    exact (hJs.sub (hFz.integral_prod_left' (μ := volume.restrict (Icc (u : ℝ) s))).measurable
      ).aemeasurable
  have hMc : ∀ᵐ ω ∂Q, ContinuousOn (fun s => Mt s ω) (Icc u M.T) := by
    filter_upwards [hac.ae_le hJc, hac.ae_le hZint] with ω hJω hz
    have hz' : IntegrableOn (fun r : ℝ => Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω)) (uIcc (u : ℝ) M.T) := by
      rw [uIcc_of_le huT']
      refine hz.2.congr_fun (fun r hr => ?_) measurableSet_Icc
      exact (joint_eq M θ Z Z ω (mem_aux hr).2.2).2.symm
    have hprim := intervalIntegral.continuousOn_primitive_interval hz'
    rw [uIcc_of_le huT'] at hprim
    have hprim' : ContinuousOn (fun s : ℝ≥0 => ∫ r in (u : ℝ)..s, Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω)) (Icc u M.T) :=
      hprim.comp NNReal.continuous_coe.continuousOn fun s hs =>
        ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    have heq : EqOn (fun s : ℝ≥0 => ∫ r in (u : ℝ)..s, Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω))
        (fun s : ℝ≥0 => ∫ r in Icc (u : ℝ) s, Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M r) (Z (min r.toNNReal M.T) ω)) (Icc u M.T) := by
      intro s hs
      simp only
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hs.1), integral_Icc_eq_integral_Ioc]
    exact hJω.sub (hprim'.congr heq.symm)
  set c : ℝ := (x - M.Lund θ u) / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hsmall := Q41c.small_time Q Mt hMm u M.T huT hMc c hc
  have hh : Tendsto (fun n : ℕ => (δ / (n : ℝ)).toNNReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => δ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat δ
    have h2 := (continuous_real_toNNReal.tendsto 0).comp h1
    rw [Real.toNNReal_zero] at h2
    exact h2
  set Bn : ℕ → Set Ω := fun n => {ω | ∃ s ∈ Icc u (u + (δ / (n : ℝ)).toNNReal),
    Mt s ω - Mt u ω ≤ -c} with hBn
  have hB : Tendsto (fun n => Q (toMeasurable Q (Bn n))) atTop (𝓝 0) := by
    simp only [measure_toMeasurable]
    exact hsmall.comp hh
  have hlim : Tendsto (fun n => ∫ ω in toMeasurable Q (Bn n), W ω ∂Q) atTop (𝓝 0) :=
    hW.tendsto_setIntegral_nhds_zero hB
  -- for `n` large, the modified contract gives a value within `∫_{B_n} W` of `v`
  have hTu : 0 < (M.T : ℝ) - u := by linarith [show (u : ℝ) < M.T from by exact_mod_cast huT]
  have hδn0 : Tendsto (fun n : ℕ => δ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat δ
  have e2 : ∀ᶠ n : ℕ in atTop, δ / (n : ℝ) < (M.T : ℝ) - u := hδn0.eventually (eventually_lt_nhds hTu)
  have e3 : ∀ᶠ n : ℕ in atTop, |M.Λ₁| * (δ / (n : ℝ)) < c := by
    have := hδn0.const_mul |M.Λ₁|
    rw [mul_zero] at this
    exact this.eventually (eventually_lt_nhds hc)
  have hev : ∀ᶠ n : ℕ in atTop, (∫ ω, ((∫ r in Icc (u : ℝ) (M.hitTime θ u (x + δ) η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
        + (if M.hitTime θ u (x + δ) η Z J ω < M.T then g (M.hitTime θ u (x + δ) η Z J ω)
          else 0)) ∂Q) ≤
      sSup (M.valSetWith S g θ u x) + ∫ ω in toMeasurable Q (Bn n), W ω ∂Q := by
    filter_upwards [eventually_ge_atTop 1, e2, e3] with n hn1 hn2 hn3
    set N : ℝ := (n : ℝ) with hN
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast hn1
    have hδN : 0 ≤ δ / N := div_nonneg hδ.le hNpos.le
    have hδn : (u : ℝ) + δ / N ≤ M.T := by linarith
    obtain ⟨hAn, hle⟩ := Q71e.shift_admissible M θ hA22 S u x δ N hδ hNpos hδn η Z J hA
    set ηn := Q71e.shiftEta M θ u δ N η with hηn
    obtain ⟨⟨hηnp, Kn, hηnb⟩, _, _, hdrn⟩ := id hAn
    have hτn : AEMeasurable (M.hitTime θ u x ηn Z J) Q :=
      (HitM.hitTime_aemeas M θ hA22 h31 S u huT.le x ηn Z J hAn).mono_ac hac
    have hhN : (((δ / N).toNNReal : ℝ≥0) : ℝ) = δ / N := Real.coe_toNNReal _ hδN
    set tn : ℝ≥0 := u + (δ / N).toNNReal with htndef
    have htn : (tn : ℝ) = u + δ / N := by rw [htndef, NNReal.coe_add, hhN]
    have htnT : tn ≤ M.T := by rw [← NNReal.coe_le_coe, htn]; exact hδn
    obtain ⟨hFn, -⟩ := joint_meas M θ hA22 ηn Z hηnp hZp
    set Kbn : ℝ := |Kn| + |M.C₀| with hKbn
    have hηnabs : ∀ r : ℝ≥0, u ≤ r → r ≤ M.T → ∀ ω, |ηn r ω| ≤ Kbn := by
      intro r h1 h2 ω
      have h3 := hηnb r h1 h2 ω
      rw [abs_le, hKbn]; constructor <;> linarith [le_abs_self Kn, neg_abs_le Kn,
        le_abs_self M.C₀, neg_abs_le M.C₀, abs_nonneg Kn, abs_nonneg M.C₀]
    -- pathwise integrability for the modified contract
    have hintn : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => M.Ih θ r (Z r.toNNReal ω) -
        ηn r.toNNReal ω) (Icc (u : ℝ) M.T) := by
      filter_upwards [hint] with ω hω
      have hd : IntegrableOn (fun r : ℝ => η r.toNNReal ω - ηn r.toNNReal ω) (Icc (u : ℝ) M.T) := by
        refine Integrable.mono' (integrableOn_const measure_Icc_lt_top.ne (C := Kb + Kbn))
          ((Q71f.path_aesm hηp M.T u ω).sub (Q71f.path_aesm hηnp M.T u ω)) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun r hr => ?_
        have hm := mem_aux hr
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hηabs _ hm.1 hm.2.1 ω) (hηnabs _ hm.1 hm.2.1 ω))
      refine (hω.add hd).congr_fun (fun r _ => ?_) measurableSet_Icc
      simp only [Pi.add_apply]; ring
    set Pn : Ω → ℝ := fun ω => (∫ r in Icc (u : ℝ) (M.hitTime θ u x ηn Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω))
        + (if M.hitTime θ u x ηn Z J ω < M.T then g (M.hitTime θ u x ηn Z J ω) else 0)
      with hPn
    have hPnm : AEStronglyMeasurable Pn Q := by
      have h1 := stop_aesm Q (u : ℝ) M.T _ hFn (M.hitTime θ u x ηn Z J) hτn
        (fun ω => by exact_mod_cast hit_le_T M θ u x ηn Z J ω)
        (fun r ω => M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω)
        (fun ω r hr => by rw [(joint_eq M θ Z ηn ω (mem_aux hr).2.2).1])
      have hf : Measurable fun s : ℝ≥0 => if s < M.T then g s else 0 :=
        Measurable.ite measurableSet_Iio (hgm.comp measurable_coe_nnreal_real) measurable_const
      exact h1.add (hf.comp_aemeasurable hτn).aestronglyMeasurable
    have hPnb : ∀ᵐ ω ∂Q, ‖Pn ω‖ ≤ Y ω + ((Kb + Kbn) * ((M.T : ℝ) - u) + K) := by
      filter_upwards [hac.ae_le hint, hac.ae_le hintn] with ω hω hωn
      have h1 := stop_abs_le (u : ℝ) M.T _ hωn (M.hitTime θ u x ηn Z J ω) (hit_le_T M θ u x ηn Z J ω)
      have h2 : ∫ r in Icc (u : ℝ) M.T, |M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω| ≤
          Y ω + (Kb + Kbn) * ((M.T : ℝ) - u) := by
        have hgi : IntegrableOn (fun r : ℝ => |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| +
            (Kb + Kbn)) (Icc (u : ℝ) M.T) :=
          hω.abs.add (integrableOn_const measure_Icc_lt_top.ne)
        have hstep : ∫ r in Icc (u : ℝ) M.T, |M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω| ≤
            ∫ r in Icc (u : ℝ) M.T, (|M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| +
              (Kb + Kbn)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun r => abs_nonneg _) hgi ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          refine Eventually.of_forall fun r hr => ?_
          have hm := mem_aux hr
          have e1 := hηabs _ hm.1 hm.2.1 ω
          have e2 := hηnabs _ hm.1 hm.2.1 ω
          calc |M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω| ≤
                |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| +
                  |η r.toNNReal ω - ηn r.toNNReal ω| := abs_sub_le _ _ _
            _ ≤ _ := add_le_add le_rfl ((abs_sub _ _).trans (add_le_add e1 e2))
        have heq : ∫ r in Icc (u : ℝ) M.T, (|M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| +
              (Kb + Kbn)) = Y ω + (Kb + Kbn) * ((M.T : ℝ) - u) := by
          rw [integral_add hω.abs (integrableOn_const measure_Icc_lt_top.ne), setIntegral_const,
            Real.volume_real_Icc_of_le huT', smul_eq_mul]
          ring
        rw [← heq]; exact hstep
      have h3 : |(if M.hitTime θ u x ηn Z J ω < M.T then g (M.hitTime θ u x ηn Z J ω) else 0)|
          ≤ K := by
        split_ifs
        · exact hK _
        · simpa using hK0
      rw [Real.norm_eq_abs]
      calc |Pn ω| ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (h1.trans h2) h3
        _ = _ := by ring
    have hPni : Integrable Pn Q :=
      Integrable.mono' (hYi.add (integrable_const _)) hPnm hPnb
    have hmemn : (∫ ω, Pn ω ∂Q) ∈ M.valSetWith S g θ u x :=
      ⟨ηn, Z, J, I, hAn, hI, hintn, hPni, rfl⟩
    have hsup := le_csSup hbdd hmemn
    set P : Ω → ℝ := fun ω => (∫ r in Icc (u : ℝ) (M.hitTime θ u (x + δ) η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
        + (if M.hitTime θ u (x + δ) η Z J ω < M.T then g (M.hitTime θ u (x + δ) η Z J ω)
          else 0) with hP
    have hBm := measurableSet_toMeasurable Q (Bn n)
    have hdiff : (∫ ω, P ω ∂Q) - ∫ ω, Pn ω ∂Q ≤ ∫ ω in toMeasurable Q (Bn n), W ω ∂Q := by
      rw [← integral_sub hInt hPni, ← integral_indicator hBm]
      refine integral_mono_ae (hInt.sub hPni) (hW.indicator hBm) ?_
      filter_upwards [hac.ae_le hint, hac.ae_le hintn, hac.ae_le hdr, hac.ae_le hdrn,
        hac.ae_le hZint] with ω hω hωn hd hdn hz
      have hpb := pay_bound (u : ℝ) M.T (fun r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)
        (fun r => M.Ih θ r (Z r.toNNReal ω) - ηn r.toNNReal ω) hω hωn
        (fun r hr => by
          have hm := mem_aux hr
          have := hle _ hm.1 hm.2.1 ω
          linarith) g K hK
        (M.hitTime θ u (x + δ) η Z J ω) (M.hitTime θ u x ηn Z J ω)
        (hit_le_T M θ u (x + δ) η Z J ω) (hit_le_T M θ u x ηn Z J ω)
      show P ω - Pn ω ≤ (toMeasurable Q (Bn n)).indicator W ω
      by_cases hmem : ω ∈ toMeasurable Q (Bn n)
      · rw [indicator_of_mem hmem]; exact hpb.1
      · rw [indicator_of_notMem hmem]
        have hge : tn ≤ M.hitTime θ u x ηn Z J ω := by
          by_contra hlt
          push Not at hlt
          apply hmem
          apply subset_toMeasurable
          exact incl M θ hA22 h31 u x ηn Z J ω (fun r h1 h2 => (hηnb r h1 h2 ω).2) hdn.1 hz.2
            ((δ / N).toNNReal) htnT c (by rw [hcdef]; ring) (by rw [hhN]; exact hn3.le) hlt
        exact hpb.2 (hit_eq M θ hA22 u x δ N hNpos hδ.le η Z J ω
          (fun r h1 h2 => (hηb r h1 h2 ω).2) hd.1 tn htn htnT hge)
    linarith
  have hfin : Tendsto (fun n => sSup (M.valSetWith S g θ u x) +
      ∫ ω in toMeasurable Q (Bn n), W ω ∂Q) atTop (𝓝 (sSup (M.valSetWith S g θ u x))) := by
    have := hlim.const_add (sSup (M.valSetWith S g θ u x))
    rwa [add_zero] at this
  exact ge_of_tendsto hfin hev

end Q41e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61i

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma comp_meas (hM : M.A22) {X : Type} [MeasurableSpace X] (ζ' : X → Θ) (r e z a : X → ℝ)
    (c : Set X) [DecidablePred (· ∈ c)] (hc : MeasurableSet c) (hζ' : Measurable ζ')
    (hr : Measurable r) (he : Measurable e) (hz : Measurable z) (ha : Measurable a) :
    Measurable (fun x => if x ∈ c then
      M.f (ζ' x) (r x) (e x) + (z x * a x - M.h (ζ' x) (r x) (a x)) else 0) := by
  refine Measurable.ite hc ?_ measurable_const
  exact (hM.f_meas.comp (hζ'.prodMk (hr.prodMk he))).add
    ((hz.mul ha).sub (hM.h_meas.comp (hζ'.prodMk (hr.prodMk ha))))

/-- The drift process `g_r = f(ζ_r; r, η_r) + H(ζ_r; r, Z_r)`, started at `t`, is progressive. -/
lemma g_prog (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (η Z : ℝ≥0 → Ω → ℝ) (ζ : ℝ≥0 → Ω → Θ)
    (hη : IsStronglyProgressive (S.filt t) η) (hZ : IsStronglyProgressive (S.filt t) Z)
    (hζ : IsProg (S.filt t) ζ) (hα : IsStronglyProgressive (S.filt t) (startAt t (M.alpha ζ Z))) :
    IsStronglyProgressive (S.filt t)
      (startAt t (fun r ω => M.f (ζ r ω) r (η r ω) + M.H (ζ r ω) r (Z r ω))) := by
  classical
  intro s
  have heq : (fun p : Set.Iic s × Ω =>
      startAt t (fun r ω => M.f (ζ r ω) r (η r ω) + M.H (ζ r ω) r (Z r ω)) p.1 p.2) =
      fun p => if p ∈ {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} then
        M.f (ζ p.1 p.2) ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) + (Z p.1 p.2 * startAt t (M.alpha ζ Z) p.1 p.2 -
          M.h (ζ p.1 p.2) ((p.1 : ℝ≥0) : ℝ) (startAt t (M.alpha ζ Z) p.1 p.2)) else 0 := by
    funext p
    by_cases hp : t ≤ (p.1 : ℝ≥0)
    · simp [startAt, hp, Model.H, Model.alpha]
    · simp [startAt, hp]
  rw [heq]
  letI : MeasurableSpace Ω := S.filt t s
  have hcoe : Measurable (fun p : Set.Iic s × Ω => ((p.1 : ℝ≥0) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real
  have hc : MeasurableSet {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  exact (comp_meas M hM _ _ _ _ _ _ hc (hζ s) hcoe (hη s).measurable (hZ s).measurable
    (hα s).measurable).stronglyMeasurable

end Q61i
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61j

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Clamping a stopping time into `[a, T]` (with `a` a stopping time) gives a stopping time. -/
lemma clamp_stop (𝓕 : Filtration ℝ≥0 mΩ) (a τ : Ω → ℝ≥0) (T : ℝ≥0)
    (ha : ∀ s, MeasurableSet[𝓕 s] {ω | a ω ≤ s}) (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω ≤ s}) :
    ∀ s, MeasurableSet[𝓕 s] {ω | max (a ω) (min (τ ω) T) ≤ s} := by
  intro s
  have : {ω | max (a ω) (min (τ ω) T) ≤ s} = {ω | a ω ≤ s} ∩ ({ω | τ ω ≤ s} ∪ {_ω | T ≤ s}) := by
    ext ω; simp [max_le_iff, min_le_iff]
  rw [this]
  exact (ha s).inter ((hτ s).union (MeasurableSet.const _))

/-- A stopping time bounded by `T` is `𝓕_T`-measurable. -/
lemma stop_meas (𝓕 : Filtration ℝ≥0 mΩ) (σ : Ω → ℝ≥0) (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T)
    (hσ : ∀ s, MeasurableSet[𝓕 s] {ω | σ ω ≤ s}) : Measurable[𝓕 T] σ := by
  letI : MeasurableSpace Ω := 𝓕 T
  refine measurable_of_Iic fun x => ?_
  rcases le_total x T with hx | hx
  · exact (𝓕.mono hx) _ (hσ x)
  · have : σ ⁻¹' Iic x = univ := eq_univ_of_forall fun ω => (hσT ω).trans hx
    rw [this]; exact MeasurableSet.univ

/-- `{σ < T} ∈ 𝓕_σ`. -/
lemma lt_mem (𝓕 : Filtration ℝ≥0 mΩ) (σ : Ω → ℝ≥0) (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T)
    (hσ : ∀ s, MeasurableSet[𝓕 s] {ω | σ ω ≤ s}) :
    ∀ s, MeasurableSet[𝓕 s] ({ω | σ ω < T} ∩ {ω | σ ω ≤ s}) := by
  intro s
  rcases lt_or_ge s T with hs | hs
  · have : {ω | σ ω < T} ∩ {ω | σ ω ≤ s} = {ω | σ ω ≤ s} :=
      inter_eq_right.2 fun ω h => lt_of_le_of_lt h hs
    rw [this]; exact hσ s
  · have : {ω | σ ω < T} ∩ {ω | σ ω ≤ s} = {ω | σ ω < T} :=
      inter_eq_left.2 fun ω h => (le_of_lt h).trans hs
    rw [this]
    exact (𝓕.mono hs) _ (measurableSet_lt (stop_meas 𝓕 σ T hσT hσ) measurable_const)

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- The quitting sequence is ordered: `t ≤ τ_k ≤ τ_{k+1} ≤ T`, almost surely. -/
lemma order_ae (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ) (η Z : ℝ≥0 → Ω → ℝ)
    (ζ : ℝ≥0 → Ω → Θ) (J : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ)
    (htT : t ≤ M.T) (h : M.IsAssoc S θ t x η Z ζ J τ X) :
    ∀ᵐ ω ∂S.P, ∀ k, t ≤ τ k ω ∧ τ k ω ≤ M.T ∧ τ k ω ≤ τ (k + 1) ω := by
  filter_upwards [h] with ω hω
  obtain ⟨h0, -, -, hstep⟩ := hω
  have key : ∀ k, t ≤ τ k ω ∧ τ k ω ≤ M.T := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨le_rfl, htT⟩
    | succ k ih =>
      rw [(hstep k).1]
      have := hittingBtwn_mem_Icc (u := fun (s : ℝ≥0) ω' => M.fwd (ζ (τ k ω) ω) (τ k ω)
        (X (τ k ω) ω) η Z J s ω' - M.Lund (ζ (τ k ω) ω) s) (s := Iic (0:ℝ)) ih.2 ω
      exact ⟨ih.1.trans this.1, this.2⟩
  intro k
  refine ⟨(key k).1, (key k).2, ?_⟩
  rw [(hstep k).1]
  exact le_hittingBtwn (key k).2 ω

/-- BMO bound for the effort `α = I^h(ζ; ·, Z)` from that of `Z`. -/
lemma alpha_bmo (hM : M.A22) (S : Setting Ω) (t : ℝ≥0) (ζ : ℝ≥0 → Ω → Θ) (Z : ℝ≥0 → Ω → ℝ)
    (Kz : ℝ)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖M.alpha ζ Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (M.Λ₀ ^ 2 * Kz) * S.P A := by
  intro s hts hsT A hA
  have hΛ := L34.Λ₀_pos M hM
  have hpt : ∀ ω, ∀ r ∈ Icc (s : ℝ) M.T, ‖M.alpha ζ Z r.toNNReal ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (M.Λ₀ ^ 2) * ‖Z r.toNNReal ω‖ₑ ^ 2 := by
    intro ω r hr
    have hr0 : (r.toNNReal : ℝ) ∈ Icc (0:ℝ) M.T := by
      rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg s).trans hr.1)]
      exact ⟨(NNReal.coe_nonneg s).trans hr.1, hr.2⟩
    have hb := L25.Ih_bound M (ζ r.toNNReal ω) hM hr0 (Z r.toNNReal ω)
    simp only [Model.alpha, Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_pow hΛ.le, ← mul_pow, ← ENNReal.ofReal_mul hΛ.le]
    gcongr
  calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖M.alpha ζ Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
      ≤ ∫⁻ ω in A, ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
        refine lintegral_mono fun ω => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_Icc (hpt ω)
    _ = ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M.Λ₀ ^ 2) * (ENNReal.ofReal Kz * S.P A) := by gcongr; exact hZ s hts hsT A hA
    _ ≤ ENNReal.ofReal (M.Λ₀ ^ 2 * Kz) * S.P A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]

theorem core (hM : M.Standing) (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ)
    (hD : ((t : ℝ), x) ∈ M.D θ) (η Z : ℝ≥0 → Ω → ℝ) (ζ : ℝ≥0 → Ω → Θ) (J : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (hA : M.InAinf S θ t x η Z ζ J τ X)
    (hτ : ∀ (i : ℕ) (s : ℝ≥0), MeasurableSet[S.filt t s] {ω | τ i ω ≤ s})
    (I : ℝ≥0 → Ω → ℝ) (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha ζ Z)) I)
    (i : ℕ) (hi : 1 ≤ i) :
    ENNReal.ofReal (1 - Real.exp (-(1 / M.Λ₀ ^ 3 * (1 / M.Λ₀) / 2))) *
        M.girsanov S t (M.alpha ζ Z) I {ω | τ i ω < M.T} ≤
      ∫⁻ ω, ((if τ i ω < M.T ∧ τ (i + 1) ω = M.T then 1 else 0) +
        ENNReal.ofReal (2 * M.Λ₁ / (1 / M.Λ₀)) * ((τ (i + 1) ω : ℝ≥0∞) - τ i ω))
        ∂(M.girsanov S t (M.alpha ζ Z) I) := by
  classical
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, hζ, ⟨hJ, hJc⟩, hdrift, hassoc⟩ := hA
  have htT : t ≤ M.T := by have := hD.2.1; exact_mod_cast this.le
  have hΛ := L34.Λ₀_pos M hM.a22
  set Kz' := max Kz 0 with hKz'
  have hZb' : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by gcongr; exact le_max_left _ _)
  -- clamped stopping times
  set σc : Ω → ℝ≥0 := fun ω => max t (min (τ i ω) M.T) with hσc
  set ρc : Ω → ℝ≥0 := fun ω => max (σc ω) (min (τ (i + 1) ω) M.T) with hρc
  have hσm : ∀ s, MeasurableSet[S.filt t s] {ω | σc ω ≤ s} :=
    clamp_stop (S.filt t) (fun _ => t) (τ i) M.T (fun s => MeasurableSet.const _) (hτ i)
  have hρm : ∀ s, MeasurableSet[S.filt t s] {ω | ρc ω ≤ s} :=
    clamp_stop (S.filt t) σc (τ (i + 1)) M.T hσm (hτ (i + 1))
  have htσ : ∀ ω, t ≤ σc ω := fun ω => le_max_left _ _
  have hσρ : ∀ ω, σc ω ≤ ρc ω := fun ω => le_max_left _ _
  have hσT : ∀ ω, σc ω ≤ M.T := fun ω => max_le htT (min_le_right _ _)
  have hρT : ∀ ω, ρc ω ≤ M.T := fun ω => max_le (hσT ω) (min_le_right _ _)
  set A : Set Ω := {ω | σc ω < M.T} with hAdef
  have hAm : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | σc ω ≤ s}) :=
    lt_mem (S.filt t) σc M.T hσT hσm
  -- the clamped times agree with the quitting times almost surely
  have hord := order_ae M S θ t x η Z ζ J τ X htT hassoc
  have heq : ∀ᵐ ω ∂S.P, σc ω = τ i ω ∧ ρc ω = τ (i + 1) ω := by
    filter_upwards [hord] with ω hω
    have h1 : σc ω = τ i ω := by
      simp only [hσc]; rw [min_eq_left (hω i).2.1, max_eq_right (hω i).1]
    refine ⟨h1, ?_⟩
    simp only [hρc]
    rw [h1, min_eq_left (hω (i + 1)).2.1, max_eq_right (hω i).2.2]
  -- the drift
  set g : ℝ≥0 → Ω → ℝ := fun r ω => M.f (ζ r ω) r (η r ω) + M.H (ζ r ω) r (Z r ω) with hgdef
  set l : ℝ := 1 / M.Λ₀ ^ 3 with hl
  have hg : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, l * g r ω ≤
      (1 / 2) * (M.alpha ζ Z r ω) ^ 2 - (1 / 2) * (M.alpha ζ Z r ω - l * Z r ω) ^ 2 :=
    fun r htr hrT ω => drift_exp_bound M hM.a22 (ζ r ω) ⟨r.2, by exact_mod_cast hrT⟩
      (hηb r htr hrT ω).2 (Z r ω)
  have hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) M.T) := by
    filter_upwards [hdrift] with ω h
    refine h.congr_fun (fun r hr => ?_) measurableSet_Icc
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr.1
    simp only [Model.driftζ, hgdef, Real.coe_toNNReal _ hr0]
  have hgp := Q61i.g_prog M hM.a22 S t η Z ζ hηp hZp hζ hI.1.1
  have hαb := alpha_bmo M hM.a22 S t ζ Z Kz' hZb'
  -- the drop at quitting times
  have hdrop : ∀ᵐ ω ∂S.P, ω ∈ A → ρc ω < M.T → J (ρc ω) ω - J (σc ω) ω -
      ∫ r in Icc (σc ω : ℝ) (ρc ω), g r.toNNReal ω ≤ -(1 / M.Λ₀) + M.Λ₁ * ((ρc ω : ℝ) - σc ω) := by
    filter_upwards [hassoc, hord, hJc, Conv.energy_ae_fin hJ.1, heq] with ω hω hordω hJω hEω heqω
    intro hωA hρlt
    rw [heqω.2] at hρlt
    rw [heqω.1, heqω.2]
    have hωA' : τ i ω < M.T := by rw [← heqω.1]; exact hωA
    obtain ⟨-, -, -, hstep⟩ := hω
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hX : X (τ (k + 1) ω) ω = M.R (ζ (τ (k + 1) ω) ω) (τ (k + 1) ω) := by
      rw [(hstep k).2.2, if_pos hωA']
    have hρdef := (hstep (k + 1)).1
    have hζc := (hstep (k + 1)).2.1
    have htσ0 : t ≤ τ (k + 1) ω := (hordω (k + 1)).1
    have hJc' : ContinuousOn (fun s => J s ω) (Icc (τ (k + 1) ω) M.T) :=
      hJω.mono (Icc_subset_Icc htσ0 le_rfl)
    have hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => η (min r.toNNReal M.T) ω)
        (Conv.prog_joint hηp M.T).measurable
    have hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => Z (min r.toNNReal M.T) ω)
        (Conv.prog_joint hZp M.T).measurable
    have hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (τ (k + 1) ω : ℝ) M.T) := by
      refine (Conv.integrableOn_sq hJ.1.1 M.T (NNReal.coe_nonneg (τ (k + 1) ω)) ω hEω).congr_fun
        (fun r hr => ?_) measurableSet_Icc
      have htr : t ≤ r.toNNReal := by
        rw [← Real.toNNReal_coe (r := t)]
        exact Real.toNNReal_le_toNNReal ((NNReal.coe_le_coe.2 htσ0).trans hr.1)
      simp only [startAt, if_pos htr]
    have hd : IntegrableOn (M.drift (ζ (τ (k + 1) ω) ω) η Z ω) (Icc (τ (k + 1) ω : ℝ) M.T) :=
      drift_integrableOn M (ζ (τ (k + 1) ω) ω) hM.a22 η Z ω le_rfl Kη hηm hZm
        (fun s h1 h2 => hηb s (htσ0.trans h1) h2 ω) hZ2
    have hlt : hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd (ζ (τ (k + 1) ω) ω) (τ (k + 1) ω)
        (X (τ (k + 1) ω) ω) η Z J s ω' - M.Lund (ζ (τ (k + 1) ω) ω) s) (Iic 0) (τ (k + 1) ω)
        M.T ω < M.T := by rw [← hρdef]; exact hρlt
    have hdp := quit_drop_path M hM (ζ (τ (k + 1) ω) ω) (τ (k + 1) ω) (X (τ (k + 1) ω) ω) hX
      η Z J ω hlt hJc' hd
    rw [← hρdef] at hdp
    have hint : ∫ r in Icc (τ (k + 1) ω : ℝ) (τ (k + 1 + 1) ω),
        M.drift (ζ (τ (k + 1) ω) ω) η Z ω r =
        ∫ r in Icc (τ (k + 1) ω : ℝ) (τ (k + 1 + 1) ω), g r.toNNReal ω := by
      rw [integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
      refine setIntegral_congr_fun measurableSet_Ico fun r hr => ?_
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1
      have h1 : τ (k + 1) ω ≤ r.toNNReal := by
        rw [← Real.toNNReal_coe (r := τ (k + 1) ω)]; exact Real.toNNReal_le_toNNReal hr.1
      have h2 : r.toNNReal < τ (k + 1 + 1) ω := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact hr.2
      have hz := (hζc r.toNNReal h1 h2).1
      simp only [Model.drift, hgdef, hz, Real.coe_toNNReal _ hr0]
    rw [← hint]
    exact hdp
  -- apply the abstract quitting bound
  have hq := girsanov_quit_bound_ae S t M.T htT (M.alpha ζ Z) Z g I J (M.Λ₀ ^ 2 * Kz') Kz' l
    (by positivity) (le_max_right _ _) hαb hZb' hI hJ hJc hg hgi hgp σc ρc htσ hσρ hρT hσm hρm
    A hAm (1 / M.Λ₀) M.Λ₁ (by positivity) (by positivity) hdrop
  have hQ : M.girsanov S t (M.alpha ζ Z) I = S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (M.alpha ζ Z r.toNNReal ω) ^ 2))) := rfl
  rw [← hQ] at hq
  have hQ1 : M.girsanov S t (M.alpha ζ Z) I univ = 1 := by
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact exp_bmo_unit_mean S t M.T htT (M.alpha ζ Z) I (M.Λ₀ ^ 2 * Kz') hαb hI
  set Q := M.girsanov S t (M.alpha ζ Z) I with hQdef
  have hQA : Q A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hQ1]; exact ENNReal.one_ne_top) (measure_mono (subset_univ _))
  have hac : ∀ᵐ ω ∂Q, σc ω = τ i ω ∧ ρc ω = τ (i + 1) ω :=
    (withDensity_absolutelyContinuous S.P _).ae_le heq
  have hle : ∀ s, S.filt t s ≤ mΩ := fun s => (S.filt t).le s
  have hσmeas : Measurable σc := measurable_of_Iic fun x => hle x _ (hσm x)
  have hρmeas : Measurable ρc := measurable_of_Iic fun x => hle x _ (hρm x)
  have hAmeas : MeasurableSet A := measurableSet_lt hσmeas measurable_const
  have hCm : MeasurableSet (A ∩ {ω | ρc ω = M.T}) :=
    hAmeas.inter (measurableSet_eq_fun hρmeas measurable_const)
  have hdm : Measurable fun ω => ((ρc ω : ℝ≥0∞) - σc ω) :=
    hρmeas.coe_nnreal_ennreal.sub hσmeas.coe_nnreal_ennreal
  have hset : {ω | τ i ω < M.T} =ᵐ[Q] A := by
    filter_upwards [hac] with ω hω
    change (τ i ω < M.T) = (σc ω < M.T)
    rw [hω.1]
  rw [measure_congr hset]
  have hR : ∫⁻ ω, ((if τ i ω < M.T ∧ τ (i + 1) ω = M.T then 1 else 0) +
      ENNReal.ofReal (2 * M.Λ₁ / (1 / M.Λ₀)) * ((τ (i + 1) ω : ℝ≥0∞) - τ i ω)) ∂Q =
      ∫⁻ ω, ((A ∩ {ω | ρc ω = M.T}).indicator 1 ω +
      ENNReal.ofReal (2 * M.Λ₁ / (1 / M.Λ₀)) * ((ρc ω : ℝ≥0∞) - σc ω)) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hac] with ω hω
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq, hAdef, hω.1, hω.2,
      Pi.one_apply]
  rw [hR, lintegral_add_left (measurable_one.indicator hCm), lintegral_const_mul _ hdm,
    lintegral_indicator_one hCm]
  calc ENNReal.ofReal (1 - Real.exp (-(l * (1 / M.Λ₀) / 2))) * Q A
      = Q A - ENNReal.ofReal (Real.exp (-(l * (1 / M.Λ₀) / 2))) * Q A := by
        rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
          ENNReal.sub_mul (fun _ _ => hQA), one_mul]
    _ ≤ Q (A ∩ {ω | ρc ω = M.T}) + ENNReal.ofReal (2 * M.Λ₁ / (1 / M.Λ₀)) *
          ∫⁻ ω in A, ((ρc ω : ℝ≥0∞) - σc ω) ∂Q := by
        rw [tsub_le_iff_right]
        calc Q A ≤ _ := hq
          _ = _ := by ring
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

theorem quit_step_st : ∀ (T : ℝ≥0) (C₀ Λ₀ Λ₁ : ℝ), ∃ γ c : ℝ, 0 < γ ∧ 0 ≤ c ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ),
      M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.Λ₁ = Λ₁ → M.Standing →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      ((t : ℝ), x) ∈ M.D θ →
      ∀ (η Z : ℝ≥0 → Ω → ℝ) (ζ : ℝ≥0 → Ω → Θ) (J : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
        (X : ℝ≥0 → Ω → ℝ), M.InAinf S θ t x η Z ζ J τ X →
      (∀ (i : ℕ) (s : ℝ≥0), MeasurableSet[S.filt t s] {ω | τ i ω ≤ s}) →
      ∀ I : ℝ≥0 → Ω → ℝ, IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha ζ Z)) I →
      ∀ i : ℕ, 1 ≤ i →
        ENNReal.ofReal γ * M.girsanov S t (M.alpha ζ Z) I {ω | τ i ω < M.T} ≤
          ∫⁻ ω, ((if τ i ω < M.T ∧ τ (i + 1) ω = M.T then 1 else 0) +
            ENNReal.ofReal c * ((τ (i + 1) ω : ℝ≥0∞) - τ i ω))
            ∂(M.girsanov S t (M.alpha ζ Z) I) := by
  intro T C₀ Λ₀ Λ₁
  refine ⟨1 - Real.exp (-(1 / (max Λ₀ 1) ^ 3 * (1 / max Λ₀ 1) / 2)),
    2 * max Λ₁ 0 / (1 / max Λ₀ 1), ?_, ?_, ?_⟩
  · have h1 : (0 : ℝ) < max Λ₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  · have h1 : (0 : ℝ) < max Λ₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h2 : (0 : ℝ) ≤ max Λ₁ 0 := le_max_right _ _
    positivity
  intro Θ _ M hT hC hΛ0 hΛ1 hM Ω _ S θ t x hD η Z ζ J τ X hA hτ I hI i hi
  have e0 : max Λ₀ 1 = M.Λ₀ := by rw [← hΛ0]; exact max_eq_left hM.a22.Λ₀_ge_one
  have e1 : max Λ₁ 0 = M.Λ₁ := by rw [← hΛ1]; exact max_eq_left hM.a31.Λ₁_pos.le
  rw [e0, e1]
  exact core M hM S θ t x hD η Z ζ J τ X hA hτ I hI i hi

end Q61j
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Q61f

variable {Ω : Type}

/-- A hitting time of `(-∞, 0]` before the horizon is attained, for paths continuous on `[a, T]`. -/
lemma hit_le_zero {F : ℝ≥0 → Ω → ℝ} {a T : ℝ≥0} {ω : Ω}
    (hlt : hittingBtwn F (Iic 0) a T ω < T) (hc : ContinuousOn (fun s => F s ω) (Icc a T)) :
    F (hittingBtwn F (Iic 0) a T ω) ω ≤ 0 := by
  classical
  obtain ⟨j, hj, hjF⟩ := (hittingBtwn_lt_iff (u := F) (s := Iic (0:ℝ)) (n := a) (ω := ω) T le_rfl).1 hlt
  have hex : ∃ j ∈ Icc a T, F j ω ∈ Iic (0:ℝ) := ⟨j, Ico_subset_Icc_self hj, hjF⟩
  have hcl : IsClosed (Icc a T ∩ (fun s => F s ω) ⁻¹' Iic (0:ℝ)) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem := hcl.csInf_mem ⟨j, Ico_subset_Icc_self hj, hjF⟩ (OrderBot.bddBelow _)
  simp only [hittingBtwn, if_pos hex]
  exact hmem.2

end Q61f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q417

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Pathwise integrability of `Z²` and of `α Z` (with `α = I^h(θ; ·, Z)`) on `[t, T]`. -/
lemma path_int (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (η Z : ℝ≥0 → Ω → ℝ) (hηp : IsStronglyProgressive (S.filt t) η)
    (hZp : IsStronglyProgressive (S.filt t) Z) (hZ2 : L2F (S.filt t) S.P M.T (startAt t Z)) :
    ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) ∧
      IntegrableOn (fun r : ℝ => M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω)
        (Icc (t : ℝ) M.T) := by
  obtain ⟨-, hFz⟩ := Q41e.joint_meas M θ hM η Z hηp hZp
  filter_upwards [Q61a.sq_int_ae hZ2] with ω hω
  refine ⟨hω, ?_⟩
  have hm : AEStronglyMeasurable (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
      (volume.restrict (Icc (t : ℝ) M.T)) := by
    refine (hFz.comp_measurable (measurable_id.prodMk (measurable_const (a := ω)))
      ).aestronglyMeasurable.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => (Q41e.joint_eq M θ Z Z ω (Q41e.mem_aux hr).2.2).2
  have h1 : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
      (Icc (t : ℝ) M.T) := by
    refine Integrable.mono' (hω.const_mul M.Λ₀) hm ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun r hr => ?_
    have hb := L25.Ih_bound M θ hM (Q41e.mem_aux hr).2.2 (Z r.toNNReal ω)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Z r.toNNReal ω| * |M.Ih θ r (Z r.toNNReal ω)| ≤ |Z r.toNNReal ω| *
          (M.Λ₀ * |Z r.toNNReal ω|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = M.Λ₀ * (Z r.toNNReal ω) ^ 2 := by rw [← sq_abs (Z r.toNNReal ω)]; ring
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Icc
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr.1
  simp only [Model.alpha, Real.coe_toNNReal _ hr0]
  ring

/-- The pathwise inequality behind (4.17): with `δ = L̄^θ_t − x`, the martingale part
`M_τ = J_τ − J_t − ∫_t^τ α Z` at the quitting time satisfies
`1_{τ<T} / Λ₀ + M_τ ≤ δ`. -/
lemma path_bound (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hηb : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → η s ω ≤ M.C₀)
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T))
    (hT : M.fwd θ t x η Z J M.T ω = 0)
    (hc : ContinuousOn (fun s => M.fwd θ t x η Z J s ω - M.Lund θ s) (Icc t M.T))
    (haZ : IntegrableOn (fun r : ℝ => M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω)
        (Icc (t : ℝ) M.T)) :
    (if M.hitTime θ t x η Z J ω < M.T then 1 / M.Λ₀ else 0) +
      (J (M.hitTime θ t x η Z J ω) ω - J t ω - ∫ r in Icc (t : ℝ) (M.hitTime θ t x η Z J ω),
        M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) ≤ M.Lbar θ t - x := by
  set s := M.hitTime θ t x η Z J ω with hs
  have hts : t ≤ s := le_hittingBtwn htT ω
  have hsT : s ≤ M.T := hittingBtwn_le ω
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
  have hsub : Icc (t : ℝ) s ⊆ Icc (t : ℝ) M.T := Icc_subset_Icc le_rfl hsT'
  have hΛ := L34.Λ₀_pos M hM
  -- integrals on `[t, s]`
  have hfC : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t : ℝ) s) := by
    have := LB.fC_ii M hM θ ht0 hts' hsT'
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hts'] at this
  have hds := hd.mono_set hsub
  have haZs := haZ.mono_set hsub
  set Fc := ∫ r in Icc (t : ℝ) s, M.f θ r M.C₀ with hFc
  set Dr := ∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r with hDr
  set Aint := ∫ r in Icc (t : ℝ) s, M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω
    with hAint
  have hG : 0 ≤ Fc - Dr + Aint := by
    have heq : Fc - Dr + Aint = ∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ - M.drift θ η Z ω r +
        M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) := by
      have h1 := integral_add (hfC.sub hds) haZs
      have h2 := integral_sub hfC hds
      simp only [Pi.sub_apply] at h1 h2
      rw [h1, h2]
    rw [heq]
    refine setIntegral_nonneg measurableSet_Icc fun r hr => ?_
    have hm := Q41e.mem_aux (hsub hr)
    have hr0 : 0 ≤ r := hm.2.2.1
    have hη := hηb _ hm.1 hm.2.1
    have h1 := L25.C₀_sub_le M θ hM hm.2.2 hη
    have h2 := hM.h_nonneg θ r hm.2.2 (M.Ih θ r (Z r.toNNReal ω))
    simp only [Model.drift, Model.H, Model.alpha, Real.coe_toNNReal _ hr0]
    have h3 : 0 ≤ M.C₀ - η r.toNNReal ω := by linarith
    have h4 : 0 ≤ M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω) := by
      by_contra hneg; push_neg at hneg; nlinarith
    nlinarith
  -- the forward identity
  have hLbar : M.Lbar θ s = M.Lbar θ t - Fc := by
    have := LB.Lbar_sub M hM θ ht0 hts' hsT'
    rw [intervalIntegral.integral_of_le hts', ← integral_Icc_eq_integral_Ioc] at this
    linarith
  have hid : M.fwd θ t x η Z J s ω - M.Lbar θ s =
      (x - M.Lbar θ t) + (Fc - Dr + Aint) + (J s ω - J t ω - Aint) := by
    rw [hLbar]; simp only [Model.fwd]; ring
  by_cases hlt : s < M.T
  · rw [if_pos hlt]
    have hle := Q61f.hit_le_zero (F := fun s ω => M.fwd θ t x η Z J s ω - M.Lund θ s) hlt hc
    have hs0 : ((s : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, hsT'⟩
    have hR := (h31.a27.R_bounds θ _ hs0).2
    have hcc := h31.c_ge θ _ hs0
    have hL : M.Lund θ s ≤ M.Lbar θ s - 1 / M.Λ₀ := by
      simp only [Model.Lund]; linarith
    change M.fwd θ t x η Z J s ω - M.Lund θ s ≤ 0 at hle
    linarith
  · rw [if_neg hlt]
    have hsT2 : s = M.T := le_antisymm hsT (not_lt.1 hlt)
    have hfs : M.fwd θ t x η Z J s ω = 0 := by rw [hsT2]; exact hT
    have hLs : M.Lbar θ (s : ℝ) = 0 := by rw [hsT2]; simp [Model.Lbar]
    rw [hfs, hLs] at hid
    linarith

/-- **(4.17), proof of Proposition 4.2 (i).** If the agent starts at distance `L̄^θ_t − x` below
the upper barrier, then under `ℙ^{θ,Z}` the probability that he quits before `T` is at most
`Λ₀ (L̄^θ_t − x)`. -/
theorem quit_prob (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t) (η Z J I : ℝ≥0 → Ω → ℝ)
    (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hτ : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | M.hitTime θ t x η Z J ω ≤ s}) :
    M.girsanov S t (M.alpha (fun _ _ => θ) Z) I {ω | M.hitTime θ t x η Z J ω < M.T}
      ≤ ENNReal.ofReal (M.Λ₀ * (M.Lbar θ t - x)) := by
  classical
  have := S.isProb
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJito, hJc⟩, hdr⟩ := id hA
  set α := M.alpha (fun _ _ => θ) Z with hαdef
  set τ := M.hitTime θ t x η Z J with hτdef
  have hΛ := L34.Λ₀_pos M hM
  set δ := M.Lbar θ t - x with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hZb' : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (max Kz 0) * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by gcongr; exact le_max_left _ _)
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob := (girsanov_bmo_mean_zero S t M.T htT Z _ J I K' hZK hαZ hJito hI).1
  set D : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
    (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α r.toNNReal ω) ^ 2)) with hD
  have hD1 : ∫⁻ ω, D ω ∂S.P = 1 := by
    have h := hQprob.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hDm : Measurable D := by
    have hIT : Measurable (I M.T) := ((hI.2.1 M.T).mono ((S.filt t).le _)).measurable
    have hIt : Measurable (I t) := ((hI.2.1 t).mono ((S.filt t).le _)).measurable
    have hE : Measurable (fun ω => ∫ r in Icc (t : ℝ) M.T, (α r.toNNReal ω) ^ 2) :=
      ((Q61a.en_meas hI.1.1 M.T).mono ((S.filt t).le _)).measurable
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hIT.sub hIt).sub (hE.const_mul _)))
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 with hV
  have hVm : Measurable V := K2h.rem_meas hJito.1.1 le_rfl
  have hW : ∫⁻ ω, D ω * V ω ∂S.P < ⊤ :=
    exp_bmo_energy S t M.T htT Z α I K' hZK hJito.1 hαZ hI
  -- optional stopping for the exponential supermartingale
  have hopt : ∀ l : ℝ, 0 < l → ∫⁻ ω, D ω * ENNReal.ofReal (Real.exp (-l * (J (τ ω) ω - J t ω) +
      l * ∫ r in Icc (t : ℝ) (τ ω), (α r.toNNReal ω * Z r.toNNReal ω -
        l / 2 * (Z r.toNNReal ω) ^ 2))) ∂S.P ≤ 1 := by
    intro l hl
    have hgp : IsStronglyProgressive (S.filt t)
        (startAt t (fun r ω => α r ω * Z r ω - l / 2 * (Z r ω) ^ 2)) := by
      intro s
      have h1 := hI.1.1 s
      have h2 := hJito.1.1 s
      have heq : (fun p : Set.Iic s × Ω =>
          startAt t (fun r ω => α r ω * Z r ω - l / 2 * (Z r ω) ^ 2) p.1 p.2) =
          fun p => startAt t α p.1 p.2 * startAt t Z p.1 p.2 -
            l / 2 * (startAt t Z p.1 p.2) ^ 2 := by
        funext p; simp only [startAt]; split_ifs <;> ring
      rw [heq]
      exact (h1.mul h2).sub ((h2.pow 2).const_mul _)
    have hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ =>
        α r.toNNReal ω * Z r.toNNReal ω - l / 2 * (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) := by
      filter_upwards [path_int M θ hM S t η Z hηp hZp hJito.1] with ω h
      exact h.2.sub (h.1.const_mul _)
    have h := girsanov_exp_opt S t M.T htT α Z (fun r ω => α r ω * Z r ω - l / 2 * (Z r ω) ^ 2)
      I J (M.Λ₀ ^ 2 * max Kz 0) (max Kz 0) l (by positivity) (le_max_right _ _)
      (Q61j.alpha_bmo M hM S t _ Z _ hZb') hZb' hI hJito hJc
      (fun r _ _ ω => le_of_eq (by ring)) hgi hgp (fun _ => t) τ (fun _ => le_rfl)
      (fun ω => le_hittingBtwn htT ω) (fun ω => hittingBtwn_le ω)
      (fun s => MeasurableSet.const _) hτ univ
      (by intro s; rw [univ_inter]; exact MeasurableSet.const _)
    simp only [Measure.restrict_univ] at h
    rw [← hD1]
    exact h
  -- the pointwise inequality
  have hpt : ∀ l : ℝ, 0 < l → ∀ᵐ ω ∂S.P,
      D ω * (if τ ω < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) + D ω ≤
        D ω * ENNReal.ofReal (l * δ) + D ω * (ENNReal.ofReal (l ^ 2 / 2) * V ω) +
        D ω * ENNReal.ofReal (Real.exp (-l * (J (τ ω) ω - J t ω) +
          l * ∫ r in Icc (t : ℝ) (τ ω), (α r.toNNReal ω * Z r.toNNReal ω -
            l / 2 * (Z r.toNNReal ω) ^ 2))) := by
    intro l hl
    filter_upwards [hdr, path_int M θ hM S t η Z hηp hZp hJito.1,
      HitM.gap_cont M θ h31 S t x η Z J hA htT] with ω hd hpi hc
    have hb := path_bound M θ hM h31 t htT x η Z J ω (fun s h1 h2 => (hηb s h1 h2 ω).2)
      hd.1 hd.2 hc hpi.2
    set s := τ ω with hs
    have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast (hittingBtwn_le ω : τ ω ≤ M.T)
    have hsub : Icc (t : ℝ) s ⊆ Icc (t : ℝ) M.T := Icc_subset_Icc le_rfl hsT'
    have hA2 := hpi.2.mono_set hsub
    have hZ2 := hpi.1.mono_set hsub
    set Aint := ∫ r in Icc (t : ℝ) s, α r.toNNReal ω * Z r.toNNReal ω with hAint
    set Vs := ∫ r in Icc (t : ℝ) s, (Z r.toNNReal ω) ^ 2 with hVs
    have hint : ∫ r in Icc (t : ℝ) s, (α r.toNNReal ω * Z r.toNNReal ω -
        l / 2 * (Z r.toNNReal ω) ^ 2) = Aint - l / 2 * Vs := by
      rw [integral_sub hA2 (hZ2.const_mul _), integral_const_mul]
    have hVs0 : 0 ≤ Vs := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hVle : ENNReal.ofReal Vs ≤ V ω := by
      calc ENNReal.ofReal Vs ≤ ∫⁻ r in Icc (t : ℝ) s, ENNReal.ofReal ((Z r.toNNReal ω) ^ 2) :=
            Conv.ofReal_int_le (ae_of_all _ fun _ => sq_nonneg _)
        _ = ∫⁻ r in Icc (t : ℝ) s, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
            refine lintegral_congr fun r => ?_
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        _ ≤ V ω := lintegral_mono_set hsub
    set y := -l * (J s ω - J t ω) + l * ∫ r in Icc (t : ℝ) s, (α r.toNNReal ω * Z r.toNNReal ω -
        l / 2 * (Z r.toNNReal ω) ^ 2) with hy
    have hyv : y = -l * (J s ω - J t ω) + l * (Aint - l / 2 * Vs) := by rw [hy, hint]
    have hy1 := Real.add_one_le_exp y
    have hcore : (if s < M.T then l / M.Λ₀ else 0) + 1 ≤ l * δ + l ^ 2 / 2 * Vs + Real.exp y := by
      have hm := mul_le_mul_of_nonneg_left hb hl.le
      have hlΛ : l / M.Λ₀ = l * (1 / M.Λ₀) := by ring
      split_ifs at hm ⊢ with h
      · rw [hlΛ]; nlinarith
      · nlinarith
    have hE : (if s < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) + 1 ≤
        ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * V ω + ENNReal.ofReal (Real.exp y) := by
      have hl0 : 0 ≤ l / M.Λ₀ := by positivity
      calc (if s < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) + 1
          = ENNReal.ofReal ((if s < M.T then l / M.Λ₀ else 0) + 1) := by
            split_ifs
            · rw [ENNReal.ofReal_add hl0 zero_le_one, ENNReal.ofReal_one]
            · rw [zero_add, zero_add, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (l * δ + l ^ 2 / 2 * Vs + Real.exp y) := ENNReal.ofReal_le_ofReal hcore
        _ ≤ ENNReal.ofReal (l * δ + l ^ 2 / 2 * Vs) + ENNReal.ofReal (Real.exp y) :=
            ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2 * Vs) +
              ENNReal.ofReal (Real.exp y) := by gcongr; exact ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * ENNReal.ofReal Vs +
              ENNReal.ofReal (Real.exp y) := by
              rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ l ^ 2 / 2 by positivity) (q := Vs)]
        _ ≤ _ := by gcongr
    calc D ω * (if s < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) + D ω
        = D ω * ((if s < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) + 1) := by
          rw [mul_add, mul_one]
      _ ≤ D ω * (ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * V ω +
            ENNReal.ofReal (Real.exp y)) := mul_le_mul_right hE _
      _ = _ := by rw [mul_add, mul_add]
  -- integrate
  have hτm : Measurable τ :=
    measurable_of_Iic fun s => (S.filt t).le s _ (hτ s)
  have hmeas : MeasurableSet {ω | τ ω < M.T} := measurableSet_lt hτm measurable_const
  set q := M.girsanov S t α I {ω | τ ω < M.T} with hq
  have hqD : q = ∫⁻ ω in {ω | τ ω < M.T}, D ω ∂S.P := withDensity_apply _ hmeas
  set W := ∫⁻ ω, D ω * V ω ∂S.P with hWdef
  have hmain : ∀ l : ℝ, 0 < l →
      ENNReal.ofReal (l / M.Λ₀) * q ≤ ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * W := by
    intro l hl
    have h1 : ENNReal.ofReal (l / M.Λ₀) * q =
        ∫⁻ ω, D ω * (if τ ω < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) ∂S.P := by
      rw [hqD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hmeas]
      refine lintegral_congr fun ω => ?_
      by_cases h : τ ω < M.T
      · simp [indicator, h, mul_comm]
      · simp [indicator, h]
    have h2 : ∫⁻ ω, (D ω * ENNReal.ofReal (l * δ) + D ω * (ENNReal.ofReal (l ^ 2 / 2) * V ω))
        ∂S.P = ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * W := by
      rw [lintegral_add_left (hDm.mul_const _), lintegral_mul_const _ hDm, hD1, one_mul]
      congr 1
      rw [hWdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      ring
    have hle : ENNReal.ofReal (l / M.Λ₀) * q + 1 ≤
        ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * W + 1 := by
      calc ENNReal.ofReal (l / M.Λ₀) * q + 1
          = ∫⁻ ω, D ω * (if τ ω < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) ∂S.P +
              ∫⁻ ω, D ω ∂S.P := by rw [h1, hD1]
        _ ≤ ∫⁻ ω, (D ω * (if τ ω < M.T then ENNReal.ofReal (l / M.Λ₀) else 0) + D ω) ∂S.P :=
            le_lintegral_add _ _
        _ ≤ ∫⁻ ω, ((D ω * ENNReal.ofReal (l * δ) + D ω * (ENNReal.ofReal (l ^ 2 / 2) * V ω)) +
              D ω * ENNReal.ofReal (Real.exp (-l * (J (τ ω) ω - J t ω) +
                l * ∫ r in Icc (t : ℝ) (τ ω), (α r.toNNReal ω * Z r.toNNReal ω -
                  l / 2 * (Z r.toNNReal ω) ^ 2)))) ∂S.P := lintegral_mono_ae (hpt l hl)
        _ = ∫⁻ ω, (D ω * ENNReal.ofReal (l * δ) + D ω * (ENNReal.ofReal (l ^ 2 / 2) * V ω))
              ∂S.P + ∫⁻ ω, D ω * ENNReal.ofReal (Real.exp (-l * (J (τ ω) ω - J t ω) +
                l * ∫ r in Icc (t : ℝ) (τ ω), (α r.toNNReal ω * Z r.toNNReal ω -
                  l / 2 * (Z r.toNNReal ω) ^ 2))) ∂S.P :=
            lintegral_add_left' ((hDm.mul_const _).add
              (hDm.mul (hVm.const_mul _))).aemeasurable _
        _ ≤ ENNReal.ofReal (l * δ) + ENNReal.ofReal (l ^ 2 / 2) * W + 1 := by
            rw [h2]; gcongr; exact hopt l hl
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hle
  -- pass to the limit `l → 0`
  have : IsProbabilityMeasure (M.girsanov S t α I) := hQprob
  have hqt : q ≠ ⊤ := measure_ne_top _ _
  have hWt : W ≠ ⊤ := hW.ne
  set w := W.toReal with hw
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hreal : ∀ l : ℝ, 0 < l → l / M.Λ₀ * q.toReal ≤ l * δ + l ^ 2 / 2 * w := by
    intro l hl
    have h := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt⟩) (hmain l hl)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
  have hq0 : q.toReal ≤ M.Λ₀ * δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set l := ε / (M.Λ₀ * (w + 1)) with hl
    have hlpos : 0 < l := by positivity
    have h := hreal l hlpos
    have h' : q.toReal / M.Λ₀ ≤ δ + l * w / 2 := by
      have : l * (q.toReal / M.Λ₀) ≤ l * (δ + l * w / 2) := by
        calc l * (q.toReal / M.Λ₀) = l / M.Λ₀ * q.toReal := by ring
          _ ≤ l * δ + l ^ 2 / 2 * w := h
          _ = l * (δ + l * w / 2) := by ring
      exact le_of_mul_le_mul_left this hlpos
    have h'' : q.toReal ≤ M.Λ₀ * δ + M.Λ₀ * l * w / 2 := by
      rw [div_le_iff₀ hΛ] at h'; nlinarith
    have hΛl : M.Λ₀ * l = ε / (w + 1) := by rw [hl]; field_simp
    have h3 : M.Λ₀ * l * w / 2 ≤ ε := by
      rw [hΛl, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [← ENNReal.ofReal_toReal hqt]
  exact ENNReal.ofReal_le_ofReal hq0

end Q417
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace R220p

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Pathwise form of (2.20) from an intermediate time `u`: with `N = J − J_t − ∫_t^· α Z`,
`∫_u^T (Z² + C₀ − η) ≤ (2Λ₀³ + Λ₀) [(L̄_u − 𝒳_u) − (N_T − N_u)]`. -/
lemma path_220 (hM : M.A22) {Ω : Type} (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hηb : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → η s ω ≤ M.C₀)
    (hηi : IntegrableOn (fun r : ℝ => η r.toNNReal ω) (Icc (t : ℝ) M.T))
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T))
    (hT : M.fwd θ t x η Z J M.T ω = 0)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T))
    (haZ : IntegrableOn (fun r : ℝ => M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω)
        (Icc (t : ℝ) M.T))
    (u : ℝ≥0) (htu : t ≤ u) (huT : u ≤ M.T) :
    IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) (Icc (u : ℝ) M.T) ∧
    ∫ r in Icc (u : ℝ) M.T, ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ≤
      (2 * M.Λ₀ ^ 3 + M.Λ₀) * ((M.Lbar θ u - M.fwd θ t x η Z J u ω) -
        ((J M.T ω - J t ω - ∫ r in Icc (t : ℝ) M.T,
            M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) -
         (J u ω - J t ω - ∫ r in Icc (t : ℝ) u,
            M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω))) := by
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have htT' : (t : ℝ) ≤ M.T := by exact_mod_cast htT
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  have huT' : (u : ℝ) ≤ M.T := by exact_mod_cast huT
  have hΛ := L34.Λ₀_pos M hM
  have hsubu : Icc (u : ℝ) M.T ⊆ Icc (t : ℝ) M.T := Icc_subset_Icc htu' le_rfl
  set gI : ℝ → ℝ := fun r => M.f θ r M.C₀ - M.drift θ η Z ω r +
    M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω with hgI
  have hfCT : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t : ℝ) M.T) := by
    have := LB.fC_ii M hM θ ht0 htT' le_rfl
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le htT'] at this
  have hgint : IntegrableOn gI (Icc (t : ℝ) M.T) := (hfCT.sub hd).add haZ
  set G : ℝ → ℝ := fun r => (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω with hG
  have hGint : IntegrableOn G (Icc (t : ℝ) M.T) :=
    (hZ2.add (integrableOn_const measure_Icc_lt_top.ne)).sub hηi
  -- pointwise comparison
  have hGg : ∀ r ∈ Icc (t : ℝ) M.T, G r ≤ (2 * M.Λ₀ ^ 3 + M.Λ₀) * gI r := by
    intro r hr
    have hm := Q41e.mem_aux hr
    have hr0 : 0 ≤ r := hm.2.2.1
    have hη := hηb _ hm.1 hm.2.1
    have h1 := L25.C₀_sub_le M θ hM hm.2.2 hη
    have h2 := L25.z_sq_le M θ hM hm.2.2 (Z r.toNNReal ω)
    have h3 := hM.h_nonneg θ r hm.2.2 (M.Ih θ r (Z r.toNNReal ω))
    have hgr : gI r = (M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω)) +
        M.h θ r (M.Ih θ r (Z r.toNNReal ω)) := by
      simp only [hgI, Model.drift, Model.H, Model.alpha, Real.coe_toNNReal _ hr0]; ring
    have h4 : 0 ≤ M.C₀ - η r.toNNReal ω := by linarith
    have h5 : 0 ≤ M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω) := by
      by_contra hneg; push_neg at hneg; nlinarith
    rw [hgr]
    simp only [hG]
    have h6 : 0 ≤ M.Λ₀ ^ 3 := by positivity
    nlinarith [mul_nonneg h6 h5, mul_nonneg hΛ.le h3, mul_nonneg h6 h3]
  -- the identity at a time `v ∈ [t, T]`
  have hid : ∀ v : ℝ≥0, t ≤ v → (v : ℝ) ≤ M.T →
      M.fwd θ t x η Z J v ω - M.Lbar θ v = (x - M.Lbar θ t) + (∫ r in Icc (t : ℝ) v, gI r) +
        (J v ω - J t ω - ∫ r in Icc (t : ℝ) v,
          M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) := by
    intro v htv hvT
    have htv' : (t : ℝ) ≤ v := by exact_mod_cast htv
    have hsub : Icc (t : ℝ) v ⊆ Icc (t : ℝ) M.T := Icc_subset_Icc le_rfl hvT
    have hfC := hfCT.mono_set hsub
    have hds := hd.mono_set hsub
    have haZs := haZ.mono_set hsub
    have hGeq : ∫ r in Icc (t : ℝ) v, gI r = (∫ r in Icc (t : ℝ) v, M.f θ r M.C₀) -
        (∫ r in Icc (t : ℝ) v, M.drift θ η Z ω r) +
        ∫ r in Icc (t : ℝ) v, M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω := by
      have h1 := integral_add (hfC.sub hds) haZs
      have h2 := integral_sub hfC hds
      simp only [Pi.sub_apply] at h1 h2
      simp only [hgI]
      rw [h1, h2]
    have hLbar : M.Lbar θ v = M.Lbar θ t - ∫ r in Icc (t : ℝ) v, M.f θ r M.C₀ := by
      have := LB.Lbar_sub M hM θ ht0 htv' hvT
      rw [intervalIntegral.integral_of_le htv', ← integral_Icc_eq_integral_Ioc] at this
      linarith
    rw [hGeq, hLbar]; simp only [Model.fwd]; ring
  have hidu := hid u htu huT'
  have hidT := hid M.T htT le_rfl
  have hLT : M.Lbar θ (M.T : ℝ) = 0 := by simp [Model.Lbar]
  rw [hT, hLT] at hidT
  -- split `∫_t^T = ∫_t^u + ∫_u^T`
  have hsplit : ∫ r in Icc (t : ℝ) M.T, gI r =
      (∫ r in Icc (t : ℝ) u, gI r) + ∫ r in Icc (u : ℝ) M.T, gI r := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htT',
      ← intervalIntegral.integral_of_le htu', ← intervalIntegral.integral_of_le huT']
    have hii : IntervalIntegrable gI volume (t : ℝ) M.T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htT').2 hgint
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hii.mono_set (by rw [uIcc_of_le htu', uIcc_of_le htT']; exact Icc_subset_Icc le_rfl huT'))
      (hii.mono_set (by rw [uIcc_of_le huT', uIcc_of_le htT']; exact Icc_subset_Icc htu' le_rfl))).symm
  refine ⟨hGint.mono_set hsubu, ?_⟩
  have hmono : ∫ r in Icc (u : ℝ) M.T, G r ≤ ∫ r in Icc (u : ℝ) M.T,
      (2 * M.Λ₀ ^ 3 + M.Λ₀) * gI r :=
    setIntegral_mono_on (hGint.mono_set hsubu) ((hgint.mono_set hsubu).const_mul _)
      measurableSet_Icc fun r hr => hGg r (hsubu hr)
  rw [integral_const_mul] at hmono
  have : ∫ r in Icc (u : ℝ) M.T, gI r = (M.Lbar θ u - M.fwd θ t x η Z J u ω) -
      ((J M.T ω - J t ω - ∫ r in Icc (t : ℝ) M.T,
          M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) -
       (J u ω - J t ω - ∫ r in Icc (t : ℝ) u,
          M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω)) := by
    linarith
  rw [this] at hmono
  exact hmono

/-- Almost-sure version of `path_220`, for `(η, Z) ∈ 𝒜^θ_{t,x}`. -/
theorem path_220_ae (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (S : Setting Ω) (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ)
    (hA : M.InAWith S θ t x η Z J) :
    ∀ᵐ ω ∂S.P, ∀ u : ℝ≥0, t ≤ u → u ≤ M.T →
      IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
        (Icc (u : ℝ) M.T) ∧
      ∫ r in Icc (u : ℝ) M.T, ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ≤
        (2 * M.Λ₀ ^ 3 + M.Λ₀) * ((M.Lbar θ u - M.fwd θ t x η Z J u ω) -
          ((J M.T ω - J t ω - ∫ r in Icc (t : ℝ) M.T,
              M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) -
           (J u ω - J t ω - ∫ r in Icc (t : ℝ) u,
              M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω))) := by
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJito, hJc⟩, hdr⟩ := id hA
  filter_upwards [hdr, Q417.path_int M θ hM S t η Z hηp hZp hJito.1] with ω hd hpi
  intro u htu huT
  have hηa := Q71f.path_aesm hηp M.T t ω
  have hηi : IntegrableOn (fun r : ℝ => η r.toNNReal ω) (Icc (t : ℝ) M.T) := by
    refine Integrable.mono' (integrableOn_const measure_Icc_lt_top.ne (C := |Kη| + |M.C₀|))
      hηa ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun r hr => ?_
    have hm := Q41e.mem_aux hr
    have h3 := hηb _ hm.1 hm.2.1 ω
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_abs_self Kη, neg_abs_le Kη, le_abs_self M.C₀,
      neg_abs_le M.C₀, abs_nonneg Kη, abs_nonneg M.C₀]
  exact path_220 M θ hM t htT x η Z J ω (fun s h1 h2 => (hηb s h1 h2 ω).2) hηi hd.1 hd.2
    hpi.1 hpi.2 u htu huT

end R220p
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (S : Setting Ω) (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ)
    (hA : M.InAWith S θ t x η Z J) :
    ∀ᵐ ω ∂S.P, ∀ u : ℝ≥0, t ≤ u → u ≤ M.T →
      IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
        (Icc (u : ℝ) M.T) ∧
      ∫ r in Icc (u : ℝ) M.T, ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ≤
        (2 * M.Λ₀ ^ 3 + M.Λ₀) * ((M.Lbar θ u - M.fwd θ t x η Z J u ω) -
          ((J M.T ω - J t ω - ∫ r in Icc (t : ℝ) M.T,
              M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) -
           (J u ω - J t ω - ∫ r in Icc (t : ℝ) u,
              M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω))) :=
  DynPrincipalAgent.HJB.R220p.path_220_ae M θ hM S t htT x η Z J hA
