-- Prove2me | solution 1 for RobustTrust.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:16:15.13356+00:00
-- url     : https://prove2.me/submissions/080a122e-a471-4c50-97a2-bc8453350f4b

import Mathlib
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
import Theorems.hex_a0.hex_ef.Thm_RobustTrust_lemma_2
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
import Theorems.hex_3e.hex_80.Thm_RobustTrust_lemma_3
import Theorems.hex_e4.hex_df.Thm_RobustTrust_lemma_4
import Theorems.hex_6e.hex_a2.Thm_RobustTrust_remark_2
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
import Theorems.hex_1e.hex_4c.Thm_RobustTrust_bo_region_connected
import Theorems.hex_46.hex_07.Thm_RobustTrust_bayes_optimal_exists
open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace L3
open RobustTrust
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type} [Fintype Ω]

lemma dot_sub (s : Belief Ω) (w w' : Ω → ℝ) : dot s.1 w - dot s.1 w' = dot s.1 (w - w') := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_abs_le (s : Belief Ω) (w : Ω → ℝ) : |dot s.1 w| ≤ ‖w‖ := by
  unfold dot
  calc |∑ ω, s.1 ω * w ω| ≤ ∑ ω, |s.1 ω * w ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, s.1 ω * ‖w‖ := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (s.2.1 ω)]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w ω) (s.2.1 ω)
    _ = ‖w‖ := by rw [← Finset.sum_mul, s.2.2, one_mul]

lemma dot_lip (s : Belief Ω) (w w' : Ω → ℝ) : |dot s.1 w - dot s.1 w'| ≤ dist w w' := by
  rw [dot_sub, dist_eq_norm]; exact dot_abs_le s _

lemma cont_dot_w (s : Belief Ω) : Continuous fun w : Ω → ℝ => dot s.1 w :=
  continuous_finset_sum _ fun ω _ => continuous_const.mul (continuous_apply ω)

lemma cont_dot_pair : Continuous fun p : Belief Ω × (Ω → ℝ) => dot p.1.1 p.2 :=
  continuous_finset_sum _ fun ω _ =>
    ((continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply ω).comp continuous_snd)

lemma bdd_img (s : Belief Ω) {S : Set (Ω → ℝ)} (hb : Bornology.IsBounded S) :
    BddAbove ((fun w => dot s.1 w) '' S) ∧ BddBelow ((fun w => dot s.1 w) '' S) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨⟨R, ?_⟩, ⟨-R, ?_⟩⟩ <;> rintro _ ⟨w, hw, rfl⟩ <;>
    have h1 := dot_abs_le s w <;> have h2 : ‖w‖ ≤ R := by simpa using hR hw
  · exact (le_abs_self _).trans (h1.trans h2)
  · have := neg_abs_le (dot s.1 w); linarith

lemma hull_sub_half (s : Belief Ω) (S : Set (Ω → ℝ)) (c : ℝ) (h : ∀ w ∈ S, dot s.1 w ≤ c) :
    ∀ w ∈ closure (convexHull ℝ S), dot s.1 w ≤ c := by
  have hconv : Convex ℝ {w : Ω → ℝ | dot s.1 w ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have : ∑ ω, s.1 ω * (a * x ω + b * y ω) = a * ∑ ω, s.1 ω * x ω + b * ∑ ω, s.1 ω * y ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hcl : IsClosed {w : Ω → ℝ | dot s.1 w ≤ c} := isClosed_le (cont_dot_w s) continuous_const
  exact closure_minimal (convexHull_min h hconv) hcl

lemma hull_sub_half' (s : Belief Ω) (S : Set (Ω → ℝ)) (c : ℝ) (h : ∀ w ∈ S, c ≤ dot s.1 w) :
    ∀ w ∈ closure (convexHull ℝ S), c ≤ dot s.1 w := by
  have hconv : Convex ℝ {w : Ω → ℝ | c ≤ dot s.1 w} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have : ∑ ω, s.1 ω * (a * x ω + b * y ω) = a * ∑ ω, s.1 ω * x ω + b * ∑ ω, s.1 ω * y ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hcl : IsClosed {w : Ω → ℝ | c ≤ dot s.1 w} := isClosed_le continuous_const (cont_dot_w s)
  exact closure_minimal (convexHull_min h hconv) hcl

lemma hull_bdd {S : Set (Ω → ℝ)} (hb : Bornology.IsBounded S) :
    Bornology.IsBounded (closure (convexHull ℝ S)) :=
  (isBounded_convexHull.2 hb).closure

lemma upper_hull (s : Belief Ω) {S : Set (Ω → ℝ)} (hne : S.Nonempty) (hb : Bornology.IsBounded S) :
    upperSupp (closure (convexHull ℝ S)) s = upperSupp S s := by
  unfold upperSupp
  apply le_antisymm
  · refine csSup_le ((hne.mono (subset_closure.trans' (subset_convexHull ℝ S))).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hull_sub_half s S _ (fun w hw => le_csSup (bdd_img s hb).1 (mem_image_of_mem _ hw)) w hw
  · exact csSup_le_csSup (bdd_img s (hull_bdd hb)).1 (hne.image _)
      (image_mono ((subset_convexHull ℝ S).trans subset_closure))

lemma lower_hull (s : Belief Ω) {S : Set (Ω → ℝ)} (hne : S.Nonempty) (hb : Bornology.IsBounded S) :
    lowerSupp (closure (convexHull ℝ S)) s = lowerSupp S s := by
  unfold lowerSupp
  apply le_antisymm
  · exact csInf_le_csInf (bdd_img s (hull_bdd hb)).2 (hne.image _)
      (image_mono ((subset_convexHull ℝ S).trans subset_closure))
  · refine le_csInf ((hne.mono (subset_closure.trans' (subset_convexHull ℝ S))).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hull_sub_half' s S _ (fun w hw => csInf_le (bdd_img s hb).2 (mem_image_of_mem _ hw)) w hw

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) :=
  ((continuous_apply ω).comp continuous_subtype_val).measurable

lemma meas_dot_pair (g : Belief Ω → Ω → ℝ) (hg : Measurable g) :
    Measurable (fun p : Belief Ω × Belief Ω => dot p.1.1 (g p.2)) := by
  unfold dot
  exact Finset.measurable_sum _ (fun ω _ => ((meas_coord ω).comp measurable_fst).mul
    (((measurable_pi_apply ω).comp hg).comp measurable_snd))

lemma meas_dot_diag (g : Belief Ω → Ω → ℝ) (hg : Measurable g) :
    Measurable (fun s : Belief Ω => dot s.1 (g s)) :=
  (meas_dot_pair g hg).comp (measurable_id.prodMk measurable_id)

lemma inner_meas (β : ReportStrat Ω) (F : Belief Ω × Belief Ω → ℝ) (hF : Measurable F) :
    Measurable (fun s => ∫ m, F (s, m) ∂(β.1 s)) := by
  haveI := β.2
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1) hF.stronglyMeasurable).measurable

lemma bdd_int (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (f : Belief Ω → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

lemma lower_cont (K : Set (Ω → ℝ)) (hK : IsCompact K) : Continuous (lowerSupp K) :=
  hK.continuous_sInf (f := fun (s : Belief Ω) w => dot s.1 w) cont_dot_pair

lemma upper_cont (K : Set (Ω → ℝ)) (hK : IsCompact K) : Continuous (upperSupp K) :=
  hK.continuous_sSup (f := fun (s : Belief Ω) w => dot s.1 w) cont_dot_pair

section Model
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma W_bound : ∃ B, ∀ w ∈ feasibleProfiles D, ‖w‖ ≤ B := by
  obtain ⟨B, hB⟩ := (lemma_2 D hD).1.isBounded.subset_closedBall 0
  exact ⟨B, fun w hw => by simpa using hB hw⟩

lemma hull_sub (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    profileHull g ⊆ feasibleProfiles D :=
  closure_minimal (convexHull_min (range_subset_iff.2 hg.2) (lemma_2 D hD).2.1)
    (lemma_2 D hD).1.isClosed

lemma hull_menu [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    IsMenu D (profileHull g) :=
  ⟨hull_sub D hD g hg, (range_nonempty g).mono ((subset_convexHull ℝ _).trans subset_closure),
    (lemma_2 D hD).1.of_isClosed_subset isClosed_closure (hull_sub D hD g hg),
    (convex_convexHull ℝ _).closure⟩

lemma range_bdd (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Bornology.IsBounded (range g) :=
  (lemma_2 D hD).1.isBounded.subset (range_subset_iff.2 hg.2)

lemma lower_eq [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) (s : Belief Ω) :
    lowerSupp (profileHull g) s = ⨅ m, dot s.1 (g m) := by
  unfold profileHull
  rw [lower_hull s (range_nonempty g) (range_bdd D hD g hg), lowerSupp, ← range_comp]
  rfl

lemma dot_g_bound (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    ∃ B, ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B := by
  obtain ⟨B, hB⟩ := W_bound D hD
  exact ⟨B, fun s m => (dot_abs_le s _).trans (hB _ (hg.2 m))⟩

lemma unif_bound : ∃ B, ∀ g : Belief Ω → Ω → ℝ, IsProfileMap D g →
    ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B := by
  obtain ⟨B, hB⟩ := W_bound D hD
  exact ⟨B, fun g hg s m => (dot_abs_le s _).trans (hB _ (hg.2 m))⟩

lemma agent_nonempty : Nonempty (AgentStrat D) := by
  haveI : Nonempty D.A := hD.1
  exact ⟨⟨Kernel.const _ (Measure.dirac (Classical.arbitrary D.A)), inferInstance⟩⟩

variable (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
include hα

lemma inner_int (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) (β : ReportStrat Ω) :
    Integrable (fun s => ∫ m, dot s.1 (g m) ∂(β.1 s)) τ := by
  haveI := β.2
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  refine bdd_int τ _ (inner_meas β _ (meas_dot_pair g hg.1)) B fun s => ?_
  have := norm_integral_le_of_norm_le_const (μ := β.1 s) (f := fun m => dot s.1 (g m)) (C := B)
    (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hB s m)
  simpa using this

lemma diag_int (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Integrable (fun s : Belief Ω => dot s.1 (g s)) τ := by
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  exact bdd_int τ _ (meas_dot_diag g hg.1) B fun s => hB s s

lemma lower_int [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Integrable (fun s => lowerSupp (profileHull g) s) τ := by
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  refine bdd_int τ _ (lower_cont _ (hull_menu D hD g hg).2.2.1).measurable B fun s => ?_
  rw [lower_eq D hD g hg s]
  obtain ⟨m⟩ := ‹Nonempty (Belief Ω)›
  have hbdd : BddBelow (range fun m => dot s.1 (g m)) := ⟨-B, by
    rintro _ ⟨m, rfl⟩; have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith⟩
  rw [abs_le]; constructor
  · exact le_ciInf fun m => by have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith
  · exact (ciInf_le hbdd m).trans ((le_abs_self _).trans (hB s m))

lemma formula_le [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g)
    (β : ReportStrat Ω) :
    ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ ≤ payoffVg τ α β g := by
  haveI := β.2
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  unfold payoffVg
  rw [integral_add ((diag_int D hD τ α hα g hg).const_mul _)
    ((lower_int D hD τ α hα g hg).const_mul _), integral_const_mul, integral_const_mul]
  have h1 : ∫ s, lowerSupp (profileHull g) s ∂τ ≤ ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ := by
    refine integral_mono (lower_int D hD τ α hα g hg) (inner_int D hD τ α hα g hg β) fun s => ?_
    have hbdd : BddBelow (range fun m => dot s.1 (g m)) := ⟨-B, by
      rintro _ ⟨m, rfl⟩; have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith⟩
    have hle : ∀ m, lowerSupp (profileHull g) s ≤ dot s.1 (g m) := fun m => by
      rw [lower_eq D hD g hg s]; exact ciInf_le hbdd m
    have hi : Integrable (fun m => dot s.1 (g m)) (β.1 s) :=
      bdd_int _ _ ((meas_dot_pair g hg.1).comp (measurable_const.prodMk measurable_id)) B (hB s)
    calc lowerSupp (profileHull g) s = ∫ m, lowerSupp (profileHull g) s ∂(β.1 s) := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi hle
  have := mul_le_mul_of_nonneg_left h1 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  linarith

lemma approx_beta [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g)
    (ε : ℝ) (hε : 0 < ε) : ∃ β : ReportStrat Ω,
    payoffVg τ α β g ≤ ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ + ε := by
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  have htb : TotallyBounded (range g) :=
    (lemma_2 D hD).1.totallyBounded.subset (range_subset_iff.2 hg.2)
  obtain ⟨t, hts, htf, hcov⟩ := finite_approx_of_totallyBounded htb ε hε
  obtain ⟨n, f, hf⟩ := htf.fin_embedding
  have hmem : ∀ i, ∃ m, g m = f i := fun i => hts (hf ▸ mem_range_self i)
  choose mi hmi using hmem
  obtain ⟨m0⟩ := ‹Nonempty (Belief Ω)›
  have hn : 0 < n := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov (mem_range_self m0))
    rw [← hf] at hy
    obtain ⟨i, -⟩ := hy
    exact Nat.pos_of_ne_zero fun h => (h ▸ i).elim0
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set φ : Belief Ω × Fin n → EReal := fun p => ((-dot p.1.1 (g (mi p.2)) : ℝ) : EReal)
  have hφ : Continuous φ := by
    refine continuous_coe_real_ereal.comp ?_
    refine continuous_prod_of_discrete_right.2 fun i => ?_
    exact ((cont_dot_pair (Ω := Ω)).comp (continuous_id.prodMk (continuous_const (y := g (mi i))))).neg
  obtain ⟨k, hk, hkmax⟩ := MeasurableSelection.exists_measurable_argmax_usc φ hφ.upperSemicontinuous
  have hmin : ∀ s i, dot s.1 (g (mi (k s))) ≤ dot s.1 (g (mi i)) := fun s i => by
    have h1 : φ (s, i) ≤ φ (s, k s) := by rw [hkmax s]; exact le_iSup (fun j => φ (s, j)) i
    simp only [φ, EReal.coe_le_coe_iff] at h1
    linarith
  have hmeas : Measurable fun s => mi (k s) := Measurable.of_discrete.comp hk
  refine ⟨⟨Kernel.deterministic _ hmeas, inferInstance⟩, ?_⟩
  have hbdd : ∀ s : Belief Ω, BddBelow (range fun m => dot s.1 (g m)) := fun s => ⟨-B, by
    rintro _ ⟨m, rfl⟩; have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith⟩
  have hpt : ∀ s, dot s.1 (g (mi (k s))) ≤ lowerSupp (profileHull g) s + ε := fun s => by
    rw [lower_eq D hD g hg s]
    have : dot s.1 (g (mi (k s))) - ε ≤ ⨅ m, dot s.1 (g m) := le_ciInf fun m => by
      obtain ⟨y, hy, hdy⟩ := mem_iUnion₂.1 (hcov (mem_range_self m))
      rw [← hf] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [mem_ball, ← hmi i] at hdy
      have h1 := dot_lip s (g m) (g (mi i))
      have h2 := hmin s i
      rw [abs_le] at h1
      linarith [h1.1, h1.2]
    linarith
  unfold payoffVg
  simp only [Kernel.deterministic_apply]
  have hint : ∀ s : Belief Ω, ∫ m, dot s.1 (g m) ∂(Measure.dirac (mi (k s))) =
      dot s.1 (g (mi (k s))) := fun s => integral_dirac _ _
  simp_rw [hint]
  have hi2 : Integrable (fun s : Belief Ω => dot s.1 (g (mi (k s)))) τ :=
    bdd_int τ _ ((meas_dot_pair g hg.1).comp (measurable_id.prodMk hmeas)) B fun s => hB s _
  rw [integral_add ((diag_int D hD τ α hα g hg).const_mul _)
    ((lower_int D hD τ α hα g hg).const_mul _), integral_const_mul, integral_const_mul]
  have h1 : ∫ s, dot s.1 (g (mi (k s))) ∂τ ≤ ∫ s, lowerSupp (profileHull g) s ∂τ + ε := by
    have := integral_mono hi2 ((lower_int D hD τ α hα g hg).add (integrable_const ε)) hpt
    simp only [Pi.add_apply] at this
    rwa [integral_add (lower_int D hD τ α hα g hg) (integrable_const ε), integral_const,
      probReal_univ, one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  nlinarith [hα.1]

lemma wcg_eq [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    worstCaseG τ α g =
      ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ := by
  haveI : Nonempty (ReportStrat Ω) := ⟨⟨Kernel.id, inferInstance⟩⟩
  have hbdd : BddBelow (range fun β => payoffVg τ α β g) :=
    ⟨_, by rintro _ ⟨β, rfl⟩; exact formula_le D hD τ α hα g hg β⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨β, hβ⟩ := approx_beta D hD τ α hα g hg ε hε
    exact (ciInf_le hbdd β).trans hβ
  · exact le_ciInf (formula_le D hD τ α hα g hg)

lemma payoffVg_abs (g : Belief Ω → Ω → ℝ) (B : ℝ)
    (hB : ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B) (β : ReportStrat Ω) : |payoffVg τ α β g| ≤ B := by
  haveI := β.2
  unfold payoffVg
  have h1 : |∫ s, dot s.1 (g s) ∂τ| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := τ) (f := fun s => dot s.1 (g s)) (C := B)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hB s s)
    simpa using this
  have h2 : |∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun s => ∫ m, dot s.1 (g m) ∂(β.1 s)) (C := B)
      (Filter.Eventually.of_forall fun s => by
        have := norm_integral_le_of_norm_le_const (μ := β.1 s) (f := fun m => dot s.1 (g m))
          (C := B) (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hB s m)
        simpa using this)
    simpa using this
  have ha : 0 ≤ 1 - α := by linarith [hα.2]
  calc |α * ∫ s, dot s.1 (g s) ∂τ + (1 - α) * ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ|
      ≤ |α * ∫ s, dot s.1 (g s) ∂τ| + |(1 - α) * ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ| :=
        abs_add_le _ _
    _ = α * |∫ s, dot s.1 (g s) ∂τ| + (1 - α) * |∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg ha]
    _ ≤ α * B + (1 - α) * B := add_le_add (mul_le_mul_of_nonneg_left h1 hα.1)
        (mul_le_mul_of_nonneg_left h2 ha)
    _ = B := by ring

lemma wcg_abs (g : Belief Ω → Ω → ℝ) (B : ℝ)
    (hB : ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B) : |worstCaseG τ α g| ≤ B := by
  haveI : Nonempty (ReportStrat Ω) := ⟨⟨Kernel.id, inferInstance⟩⟩
  obtain ⟨β⟩ := ‹Nonempty (ReportStrat Ω)›
  have hbdd : BddBelow (range fun β => payoffVg τ α β g) := ⟨-B, by
    rintro _ ⟨β, rfl⟩; have := payoffVg_abs D hD τ α hα g B hB β; rw [abs_le] at this; exact this.1⟩
  rw [abs_le]; constructor
  · exact le_ciInf fun β => by
      have := payoffVg_abs D hD τ α hα g B hB β; rw [abs_le] at this; exact this.1
  · exact (ciInf_le hbdd β).trans ((le_abs_self _).trans (payoffVg_abs D hD τ α hα g B hB β))


lemma opt_eq : optValue D τ α =
    ⨆ g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g}, worstCaseG τ α g.1 := by
  obtain ⟨B, hB⟩ := unif_bound D hD
  haveI := agent_nonempty D hD
  obtain ⟨σ0⟩ := ‹Nonempty (AgentStrat D)›
  haveI : Nonempty {g : Belief Ω → Ω → ℝ // IsProfileMap D g} :=
    ⟨⟨stratProfile D σ0, (lemma_2 D hD).2.2.1 σ0⟩⟩
  have hb1 : BddAbove (range fun g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g} =>
      worstCaseG τ α g.1) := ⟨B, by
    rintro _ ⟨g, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα g.1 B (hB g.1 g.2))⟩
  have hb2 : BddAbove (range fun σ => worstCase D τ α σ) := ⟨B, by
    rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα _ B (hB _ ((lemma_2 D hD).2.2.1 σ)))⟩
  unfold optValue
  apply le_antisymm
  · exact ciSup_le fun σ => le_ciSup hb1 ⟨stratProfile D σ, (lemma_2 D hD).2.2.1 σ⟩
  · refine ciSup_le fun g => ?_
    obtain ⟨σ, hσ⟩ := (lemma_2 D hD).2.2.2 g.1 g.2
    have : stratProfile D σ = g.1 := funext hσ
    calc worstCaseG τ α g.1 = worstCase D τ α σ := by rw [← this]; rfl
      _ ≤ _ := le_ciSup hb2 σ

lemma menu_int (C : Set (Ω → ℝ)) (hC : IsCompact C) :
    Integrable (fun s => α * upperSupp C s + (1 - α) * lowerSupp C s) τ := by
  have hc : Continuous (fun s => α * upperSupp C s + (1 - α) * lowerSupp C s) :=
    (continuous_const.mul (upper_cont C hC)).add (continuous_const.mul (lower_cont C hC))
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)

lemma formula_int [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Integrable (fun s => α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) τ :=
  ((diag_int D hD τ α hα g hg).const_mul _).add ((lower_int D hD τ α hα g hg).const_mul _)

lemma G_le_wcg [Nonempty (Belief Ω)] (C : Set (Ω → ℝ)) (hC : IsMenu D C)
    (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g)
    (hsel : ∀ m, g m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (g m)) :
    menuValue τ α C ≤ worstCaseG τ α g := by
  rw [wcg_eq D hD τ α hα g hg]
  unfold menuValue
  refine integral_mono (menu_int D hD τ α hα C hC.2.2.1) (formula_int D hD τ α hα g hg) fun s => ?_
  have hu : upperSupp C s = dot s.1 (g s) := IsGreatest.csSup_eq
    ⟨mem_image_of_mem _ (hsel s).1, by rintro _ ⟨w, hw, rfl⟩; exact (hsel s).2 w hw⟩
  have hsub : profileHull g ⊆ C :=
    closure_minimal (convexHull_min (range_subset_iff.2 fun m => (hsel m).1) hC.2.2.2)
      hC.2.2.1.isClosed
  have hl : lowerSupp C s ≤ lowerSupp (profileHull g) s :=
    csInf_le_csInf (bdd_img s hC.2.2.1.isBounded).2
      ((hull_menu D hD g hg).2.1.image _) (image_mono hsub)
  rw [hu]
  have := mul_le_mul_of_nonneg_left hl (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  linarith

lemma select (C : Set (Ω → ℝ)) (hC : IsMenu D C) :
    ∃ g : Belief Ω → Ω → ℝ, IsProfileMap D g ∧ ∀ m, g m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (g m) := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC.2.2.1
  haveI : Nonempty C := hC.2.1.to_subtype
  set φ : Belief Ω × C → EReal := fun p => ((dot p.1.1 p.2.1 : ℝ) : EReal)
  have hφ : Continuous φ := continuous_coe_real_ereal.comp
    ((cont_dot_pair (Ω := Ω)).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc φ hφ.upperSemicontinuous
  refine ⟨fun m => (f m).1, ⟨measurable_subtype_coe.comp hf, fun m => hC.1 (f m).2⟩,
    fun m => ⟨(f m).2, fun w hw => ?_⟩⟩
  have h1 : φ (m, ⟨w, hw⟩) ≤ φ (m, f m) := by
    rw [hfmax m]; exact le_iSup (fun y => φ (m, y)) ⟨w, hw⟩
  simpa [φ] using h1

lemma G_le_opt [Nonempty (Belief Ω)] (C : Set (Ω → ℝ)) (hC : IsMenu D C) :
    menuValue τ α C ≤ optValue D τ α := by
  obtain ⟨B, hB⟩ := unif_bound D hD
  obtain ⟨g, hg, hsel⟩ := select D hD α hα C hC
  have hb1 : BddAbove (range fun g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g} =>
      worstCaseG τ α g.1) := ⟨B, by
    rintro _ ⟨g, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα g.1 B (hB g.1 g.2))⟩
  rw [opt_eq D hD τ α hα]
  exact (G_le_wcg D hD τ α hα C hC g hg hsel).trans (le_ciSup hb1 ⟨g, hg⟩)

lemma wcg_le_G [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    worstCaseG τ α g ≤ menuValue τ α (profileHull g) := by
  rw [wcg_eq D hD τ α hα g hg]
  unfold menuValue
  have hK := hull_menu D hD g hg
  refine integral_mono (formula_int D hD τ α hα g hg) (menu_int D hD τ α hα _ hK.2.2.1) fun s => ?_
  have hu : dot s.1 (g s) ≤ upperSupp (profileHull g) s :=
    le_csSup (bdd_img s hK.2.2.1.isBounded).1
      (mem_image_of_mem _ (subset_closure (subset_convexHull ℝ _ (mem_range_self s))))
  have := mul_le_mul_of_nonneg_left hu hα.1
  simp only
  linarith

open TopologicalSpace in
lemma close_pt (K1 K2 : NonemptyCompacts (feasibleProfiles D)) (w : feasibleProfiles D)
    (hw : w ∈ (K1 : Set (feasibleProfiles D))) :
    ∃ w' ∈ (K2 : Set (feasibleProfiles D)), dist w w' ≤ dist K1 K2 := by
  obtain ⟨y, hy, hd⟩ := K2.isCompact.exists_infDist_eq_dist K2.nonempty w
  refine ⟨y, hy, ?_⟩
  rw [← hd, NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem hw (hausdorffEDist_ne_top_of_nonempty_of_bounded
    K1.nonempty K2.nonempty K1.isCompact.isBounded K2.isCompact.isBounded)

open TopologicalSpace in
lemma upper_lip (K1 K2 : NonemptyCompacts (feasibleProfiles D)) (s : Belief Ω) :
    upperSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s ≤
      upperSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s + dist K1 K2 := by
  have hb2 : Bornology.IsBounded (Subtype.val '' (K2 : Set (feasibleProfiles D))) :=
    (lemma_2 D hD).1.isBounded.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  refine csSup_le (K1.nonempty.image _ |>.image _) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨w', hw', hd⟩ := close_pt D hD α hα K1 K2 w hw
  have h1 := dot_lip s w.1 w'.1
  have h2 : dot s.1 w'.1 ≤ upperSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s :=
    le_csSup (bdd_img s hb2).1 (mem_image_of_mem _ (mem_image_of_mem _ hw'))
  rw [Subtype.dist_eq] at hd
  rw [abs_le] at h1
  linarith [h1.2]

open TopologicalSpace in
lemma lower_lip (K1 K2 : NonemptyCompacts (feasibleProfiles D)) (s : Belief Ω) :
    lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s ≤
      lowerSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s + dist K1 K2 := by
  have hb2 : Bornology.IsBounded (Subtype.val '' (K2 : Set (feasibleProfiles D))) :=
    (lemma_2 D hD).1.isBounded.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  have : lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s - dist K1 K2 ≤
      lowerSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s := by
    refine le_csInf (K1.nonempty.image _ |>.image _) ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨w', hw', hd⟩ := close_pt D hD α hα K1 K2 w hw
    have h1 := dot_lip s w.1 w'.1
    have h2 : lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s ≤ dot s.1 w'.1 :=
      csInf_le (bdd_img s hb2).2 (mem_image_of_mem _ (mem_image_of_mem _ hw'))
    rw [Subtype.dist_eq] at hd
    rw [abs_le] at h1
    linarith [h1.1]
  linarith

open TopologicalSpace in
lemma Γ_lip (K1 K2 : NonemptyCompacts (feasibleProfiles D)) :
    menuValue τ α (Subtype.val '' (K1 : Set (feasibleProfiles D))) ≤
      menuValue τ α (Subtype.val '' (K2 : Set (feasibleProfiles D))) + dist K1 K2 := by
  have hc : ∀ K : NonemptyCompacts (feasibleProfiles D),
      IsCompact (Subtype.val '' (K : Set (feasibleProfiles D))) :=
    fun K => K.isCompact.image continuous_subtype_val
  unfold menuValue
  have hpt : ∀ s, α * upperSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s +
      (1 - α) * lowerSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s ≤
      (α * upperSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s +
      (1 - α) * lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s) + dist K1 K2 := by
    intro s
    have h1 := upper_lip D hD α hα K1 K2 s
    have h2 := lower_lip D hD α hα K2 K1 s
    rw [dist_comm] at h2
    have := mul_le_mul_of_nonneg_left h1 hα.1
    have := mul_le_mul_of_nonneg_left h2 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
    nlinarith
  have := integral_mono (menu_int D hD τ α hα _ (hc K1))
    ((menu_int D hD τ α hα _ (hc K2)).add (integrable_const (dist K1 K2))) hpt
  simp only [Pi.add_apply] at this
  rwa [integral_add (menu_int D hD τ α hα _ (hc K2)) (integrable_const _), integral_const,
    probReal_univ, one_smul] at this

open TopologicalSpace in
lemma exists_max_menu [Nonempty (Belief Ω)] :
    ∃ C, IsMenu D C ∧ ∀ C', IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C := by
  haveI : CompactSpace (feasibleProfiles D) := isCompact_iff_compactSpace.1 (lemma_2 D hD).1
  have hne : (feasibleProfiles D).Nonempty := by
    haveI := agent_nonempty D hD
    obtain ⟨σ⟩ := ‹Nonempty (AgentStrat D)›
    obtain ⟨m⟩ := ‹Nonempty (Belief Ω)›
    exact ⟨_, ⟨privAt D σ m, rfl⟩⟩
  haveI : Nonempty (feasibleProfiles D) := hne.to_subtype
  set Γ : NonemptyCompacts (feasibleProfiles D) → ℝ :=
    fun K => menuValue τ α (Subtype.val '' (K : Set (feasibleProfiles D)))
  have hΓ : Continuous Γ :=
    (LipschitzWith.of_le_add fun K1 K2 => Γ_lip D hD τ α hα K1 K2).continuous
  obtain ⟨K, -, hK⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hΓ.continuousOn
  have hsubW : Subtype.val '' (K : Set (feasibleProfiles D)) ⊆ feasibleProfiles D := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have hKne : (Subtype.val '' (K : Set (feasibleProfiles D))).Nonempty := K.nonempty.image _
  have hKb : Bornology.IsBounded (Subtype.val '' (K : Set (feasibleProfiles D))) :=
    (lemma_2 D hD).1.isBounded.subset hsubW
  set C := closure (convexHull ℝ (Subtype.val '' (K : Set (feasibleProfiles D))))
  have hCW : C ⊆ feasibleProfiles D :=
    closure_minimal (convexHull_min hsubW (lemma_2 D hD).2.1) (lemma_2 D hD).1.isClosed
  have hCm : IsMenu D C := ⟨hCW, hKne.mono ((subset_convexHull ℝ _).trans subset_closure),
    (lemma_2 D hD).1.of_isClosed_subset isClosed_closure hCW, (convex_convexHull ℝ _).closure⟩
  have hCK : menuValue τ α C = Γ K := by
    simp only [Γ, menuValue, C, upper_hull _ hKne hKb, lower_hull _ hKne hKb]
  refine ⟨C, hCm, fun C' hC' => ?_⟩
  have hpre : IsCompact (Subtype.val ⁻¹' C' : Set (feasibleProfiles D)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hC'.1]
    exact hC'.2.2.1
  obtain ⟨w, hw⟩ := hC'.2.1
  set K' : NonemptyCompacts (feasibleProfiles D) := ⟨⟨_, hpre⟩, ⟨⟨w, hC'.1 hw⟩, hw⟩⟩
  have : Γ K' = menuValue τ α C' := by
    simp only [Γ, K']
    rw [show ((⟨⟨_, hpre⟩, ⟨⟨w, hC'.1 hw⟩, hw⟩⟩ : NonemptyCompacts (feasibleProfiles D)) :
      Set (feasibleProfiles D)) = Subtype.val ⁻¹' C' from rfl, Subtype.image_preimage_coe,
      inter_eq_right.2 hC'.1]
  rw [← this, hCK]
  exact hK (mem_univ K')

end Model

end L3


namespace T2
open RobustTrust L3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type} [Fintype Ω]

def upc (D : DecisionProblem Ω) (C : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {v | v ∈ feasibleProfiles D ∧ ∃ w ∈ C, ∀ ω, w ω ≤ v ω}

lemma dot_mono (s : Belief Ω) (w v : Ω → ℝ) (h : ∀ ω, w ω ≤ v ω) : dot s.1 w ≤ dot s.1 v :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (s.2.1 ω)

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma upc_menu (C : Set (Ω → ℝ)) (hC : IsMenu D C) : IsMenu D (upc D C) := by
  have hW := lemma_2 D hD
  refine ⟨fun v hv => hv.1, hC.2.1.mono fun w hw => ⟨hC.1 hw, w, hw, fun _ => le_rfl⟩, ?_, ?_⟩
  · refine hW.1.of_isClosed_subset ?_ (fun v hv => hv.1)
    haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC.2.2.1
    have hS : IsClosed {p : C × (Ω → ℝ) | ∀ ω, p.1.1 ω ≤ p.2 ω} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun ω => isClosed_le ((continuous_apply ω).comp
        (continuous_subtype_val.comp continuous_fst)) ((continuous_apply ω).comp continuous_snd)
    have heq : upc D C = feasibleProfiles D ∩
        Prod.snd '' {p : C × (Ω → ℝ) | ∀ ω, p.1.1 ω ≤ p.2 ω} := by
      ext v; constructor
      · rintro ⟨hv, w, hw, hwv⟩; exact ⟨hv, ⟨⟨w, hw⟩, v⟩, hwv, rfl⟩
      · rintro ⟨hv, ⟨⟨w, hw⟩, v'⟩, hwv, rfl⟩; exact ⟨hv, w, hw, hwv⟩
    rw [heq]
    exact hW.1.isClosed.inter (isClosedMap_snd_of_compactSpace _ hS)
  · rintro v1 ⟨hv1, w1, hw1, h1⟩ v2 ⟨hv2, w2, hw2, h2⟩ a b ha hb hab
    refine ⟨hW.2.1 hv1 hv2 ha hb hab, a • w1 + b • w2, hC.2.2.2 hw1 hw2 ha hb hab, fun ω => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h1 ω) ha, mul_le_mul_of_nonneg_left (h2 ω) hb]

lemma upc_value (C : Set (Ω → ℝ)) (hC : IsMenu D C) (τ : Measure (Belief Ω))
    [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    menuValue τ α C ≤ menuValue τ α (upc D C) := by
  have hU := upc_menu D hD C hC
  have hsub : C ⊆ upc D C := fun w hw => ⟨hC.1 hw, w, hw, fun _ => le_rfl⟩
  unfold menuValue
  refine integral_mono (menu_int D hD τ α hα C hC.2.2.1) (menu_int D hD τ α hα _ hU.2.2.1)
    fun s => ?_
  have h1 : upperSupp C s ≤ upperSupp (upc D C) s :=
    csSup_le_csSup (bdd_img s hU.2.2.1.isBounded).1 (hC.2.1.image _) (image_mono hsub)
  have h2 : lowerSupp C s ≤ lowerSupp (upc D C) s := by
    refine le_csInf (hU.2.1.image _) ?_
    rintro _ ⟨v, ⟨-, w, hw, hwv⟩, rfl⟩
    exact (csInf_le (bdd_img s hC.2.2.1.isBounded).2 (mem_image_of_mem _ hw)).trans
      (dot_mono s w v hwv)
  have := mul_le_mul_of_nonneg_left h1 hα.1
  have := mul_le_mul_of_nonneg_left h2 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  simp only; linarith

lemma bo_iff (μ : Belief Ω) (σ : PrivStrat D) :
    IsBayesOptimal D μ σ ↔ ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 (payoffProfile D σ) := by
  constructor
  · rintro h _ ⟨σ', rfl⟩; exact h σ'
  · intro h σ'; exact h _ ⟨σ', rfl⟩

lemma exists_good (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ σ : AgentStrat D, IsOptimal D τ α σ ∧ ∀ m, ∃ μ, IsBayesOptimal D μ (privAt D σ m) := by
  haveI : IsProbabilityMeasure τ := hτ.1
  obtain ⟨-, -, ⟨C, hC, -, hCmax⟩, h4⟩ := lemma_3 D hD μ₀ τ hτ α hα
  have hC' := upc_menu D hD C hC
  have hmax' : ∀ C'', IsMenu D C'' → menuValue τ α C'' ≤ menuValue τ α (upc D C) :=
    fun C'' h => (hCmax C'' h).trans (upc_value D hD C hC τ α hα)
  obtain ⟨g, hg, hsel⟩ := L3.select D hD α hα _ hC'
  obtain ⟨σ, hσ⟩ := (lemma_2 D hD).2.2.2 g hg
  refine ⟨σ, h4 _ hC' hmax' σ (fun m => by rw [hσ m]; exact hsel m), fun m => ?_⟩
  have hw := hg.2 m
  have hpar : ¬ ∃ v ∈ feasibleProfiles D, ∀ ω, g m ω < v ω := by
    rintro ⟨v, hv, hlt⟩
    obtain ⟨-, w'', hw'', hle⟩ := (hsel m).1
    have hvC : v ∈ upc D C := ⟨hv, w'', hw'', fun ω => (hle ω).trans (hlt ω).le⟩
    have h1 := (hsel m).2 v hvC
    obtain ⟨ω, -, hω⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ ω, (0:ℝ) < ∑ ω, m.1 ω by rw [m.2.2]; simp)
    have h2 : 0 < dot m.1 v - dot m.1 (g m) := by
      rw [dot_sub]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (m.2.1 i) (by simp [(hlt i).le]))
        ⟨ω, Finset.mem_univ _, mul_pos hω (by simp [hlt ω])⟩
    linarith
  obtain ⟨σh, μ, hσh, hbo⟩ := (remark_2 D hD (g m) hw).2 hpar
  refine ⟨μ, (bo_iff D hD μ _).2 fun v hv => ?_⟩
  have := (bo_iff D hD μ σh).1 hbo v hv
  rw [hσh] at this
  show dot μ.1 v ≤ dot μ.1 (stratProfile D σ m)
  rw [hσ m]; exact this

lemma sel_belief [Nonempty (Belief Ω)] : ∃ μs : (Ω → ℝ) → Belief Ω, Measurable μs ∧
    ∀ w ∈ feasibleProfiles D, (∃ μ : Belief Ω, ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 w) →
      ∀ v ∈ feasibleProfiles D, dot (μs w).1 v ≤ dot (μs w).1 w := by
  have hW := (lemma_2 D hD).1
  set F : (Ω → ℝ) × Belief Ω → EReal :=
    fun p => ((dot p.2.1 p.1 - upperSupp (feasibleProfiles D) p.2 : ℝ) : EReal)
  have hF : Continuous F := continuous_coe_real_ereal.comp
    (((cont_dot_pair (Ω := Ω)).comp continuous_swap).sub
      ((upper_cont _ hW).comp continuous_snd))
  obtain ⟨μs, hμs, hmax⟩ := MeasurableSelection.exists_measurable_argmax_usc F hF.upperSemicontinuous
  refine ⟨μs, hμs, fun w hw ⟨μ, hμ⟩ v hv => ?_⟩
  have hb : ∀ ν : Belief Ω, BddAbove ((fun w => dot ν.1 w) '' feasibleProfiles D) :=
    fun ν => (bdd_img ν hW.isBounded).1
  have hle : ∀ ν : Belief Ω, F (w, ν) ≤ 0 := fun ν => by
    simp only [F, EReal.coe_nonpos]
    have h : dot ν.1 w ≤ upperSupp (feasibleProfiles D) ν := le_csSup (hb ν) (mem_image_of_mem _ hw)
    linarith
  have h0 : F (w, μ) = 0 := by
    simp only [F]
    rw [show upperSupp (feasibleProfiles D) μ = dot μ.1 w from IsGreatest.csSup_eq
      ⟨mem_image_of_mem _ hw, by rintro _ ⟨v, hv, rfl⟩; exact hμ v hv⟩]
    simp
  have hsup : (⨆ ν, F (w, ν)) = 0 := le_antisymm (iSup_le hle) (h0 ▸ le_iSup (fun ν => F (w, ν)) μ)
  have := hmax w
  rw [hsup] at this
  simp only [F, EReal.coe_eq_zero] at this
  have h : dot (μs w).1 v ≤ upperSupp (feasibleProfiles D) (μs w) :=
    le_csSup (hb (μs w)) (mem_image_of_mem _ hv)
  linarith

end

noncomputable def modK (κ : Kernel (Belief Ω) (Belief Ω)) (M : Set (Belief Ω)) (hM : MeasurableSet M)
    (τ : Measure (Belief Ω)) : Kernel (Belief Ω) (Belief Ω) where
  toFun s := (κ s).restrict M + (κ s Mᶜ) • τ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA]
    exact (Kernel.measurable_coe κ (hA.inter hM)).add
      ((Kernel.measurable_coe κ hM.compl).mul_const _)

lemma modK_apply (κ : Kernel (Belief Ω) (Belief Ω)) (M : Set (Belief Ω)) (hM : MeasurableSet M)
    (τ : Measure (Belief Ω)) (s : Belief Ω) : modK κ M hM τ s = (κ s).restrict M + (κ s Mᶜ) • τ :=
  rfl

lemma modK_markov (κ : Kernel (Belief Ω) (Belief Ω)) [IsMarkovKernel κ] (M : Set (Belief Ω))
    (hM : MeasurableSet M) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] :
    IsMarkovKernel (modK κ M hM τ) := by
  refine ⟨fun s => ⟨?_⟩⟩
  simp only [modK_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ, mul_one]
  rw [measure_add_measure_compl hM, measure_univ]

lemma modK_compl (κ : Kernel (Belief Ω) (Belief Ω)) (M : Set (Belief Ω)) (hM : MeasurableSet M)
    (τ : Measure (Belief Ω)) (hτM : τ Mᶜ = 0) (s : Belief Ω) : modK κ M hM τ s Mᶜ = 0 := by
  simp [modK_apply, Measure.restrict_apply hM.compl, hτM]

lemma dot_integral (τ : Measure (Belief Ω)) (s : Belief Ω) (h : Belief Ω → Ω → ℝ)
    (hi : Integrable h τ) : ∫ t, dot s.1 (h t) ∂τ = dot s.1 (∫ t, h t ∂τ) := by
  unfold dot
  rw [integral_finsetSum _ fun ω _ => (hi.eval ω).const_mul _]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul, eval_integral (fun i => hi.eval i)]

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma profile_int (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (h : Belief Ω → Ω → ℝ)
    (hh : IsProfileMap D h) : Integrable h τ := by
  obtain ⟨B, hB⟩ := W_bound D hD
  exact Integrable.of_bound hh.1.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun t => hB _ (hh.2 t))

lemma dot_int (ν : Measure (Belief Ω)) [IsFiniteMeasure ν] (s : Belief Ω) (h : Belief Ω → Ω → ℝ)
    (hh : IsProfileMap D h) : Integrable (fun m => dot s.1 (h m)) ν := by
  obtain ⟨B, hB⟩ := unif_bound D hD
  exact bdd_int ν _ ((meas_dot_pair h hh.1).comp (measurable_const.prodMk measurable_id)) B
    (hB h hh s)

lemma beta_M (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) : ∃ β : ReportStrat Ω,
    (∀ s, β.1 s (adviserSupport τ)ᶜ = 0) ∧ ∀ σ' : AgentStrat D, payoffV D τ α β σ' ≤ optValue D τ α := by
  classical
  haveI : IsProbabilityMeasure τ := hτ.1
  obtain ⟨β, hβ, -⟩ := lemma_4 D hD μ₀ τ hτ α hα
  haveI := β.2
  set M := adviserSupport τ
  have hM : MeasurableSet M := Measure.isClosed_support.measurableSet
  have hτM : τ Mᶜ = 0 := Measure.measure_compl_support
  have hW := lemma_2 D hD
  refine ⟨⟨modK β.1 M hM τ, modK_markov β.1 M hM τ⟩, modK_compl β.1 M hM τ hτM, fun σ' => ?_⟩
  set h := stratProfile D σ'
  have hh : IsProfileMap D h := hW.2.2.1 σ'
  have hhi := profile_int D hD τ h hh
  set wb := ∫ t, h t ∂τ
  have hwb : wb ∈ feasibleProfiles D :=
    hW.2.1.integral_mem hW.1.isClosed (Filter.Eventually.of_forall fun t => hh.2 t) hhi
  set hb : Belief Ω → Ω → ℝ := M.piecewise h (fun _ => wb)
  have hhb : IsProfileMap D hb := ⟨hh.1.piecewise hM measurable_const, fun m => by
    by_cases hm : m ∈ M
    · simp only [hb, piecewise_eq_of_mem _ _ _ hm]; exact hh.2 m
    · simp only [hb, piecewise_eq_of_notMem _ _ _ hm]; exact hwb⟩
  obtain ⟨σ'', hσ''⟩ := hW.2.2.2 hb hhb
  have hprof : stratProfile D σ'' = hb := funext hσ''
  refine le_trans (le_of_eq ?_) (hβ σ'')
  unfold payoffV
  rw [hprof]
  congr 2
  · refine integral_congr_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := τ)] with s hs
    have hs' : s ∈ M := hs
    simp only [hb, h, piecewise_eq_of_mem _ _ _ hs']
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only
    haveI : IsFiniteMeasure ((β.1 s Mᶜ) • τ) := ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    rw [modK_apply, integral_add_measure (dot_int D hD _ s h hh) (dot_int D hD _ s h hh),
      integral_smul_measure, dot_integral τ s h hhi,
      ← integral_add_compl hM (dot_int D hD _ s hb hhb)]
    congr 1
    · exact setIntegral_congr_fun hM fun m hm => by simp only [hb, piecewise_eq_of_mem _ _ _ hm, h]
    · rw [setIntegral_congr_fun hM.compl (g := fun _ => dot s.1 wb)
        (fun m hm => by simp only [hb, piecewise_eq_of_notMem _ _ _ hm]),
        setIntegral_const, measureReal_def, smul_eq_mul]

end
section Post

lemma coord_mem (a : Belief Ω) (ω : Ω) : a.1 ω ∈ Icc (0:ℝ) 1 :=
  ⟨a.2.1 ω, by
    have h := a.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => a.2.1 i) (Finset.mem_univ ω)⟩

lemma integrable_coord0 (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    Integrable (fun s : Belief Ω => s.1 ω) τ :=
  Integrable.of_bound (meas_coord ω).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun s => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2]))

lemma msgLaw_real (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (β : ReportStrat Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

lemma comp_integral (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (β : ReportStrat Ω)
    (φ : Belief Ω → ℝ) (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    ∫ m, φ m ∂(ρ.bind β.1) = ∫ s, ∫ m, φ m ∂(β.1 s) ∂ρ := by
  haveI := β.2
  have h1 : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    Measure.integral_compProd]
  exact Integrable.of_bound (hφ.comp measurable_snd).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hK p.2)

noncomputable def dens (τ : Measure (Belief Ω)) (ω : Ω) : Measure (Belief Ω) :=
  τ.withDensity (fun s => ENNReal.ofReal (s.1 ω))

lemma dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (A : Set (Belief Ω))
    (hA : MeasurableSet A) : (dens τ ω A).toReal = ∫ s in A, s.1 ω ∂τ := by
  unfold dens
  rw [withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall (fun s => (coord_mem s ω).1)
  · exact (meas_coord ω).aestronglyMeasurable

instance dens_finite (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    IsFiniteMeasure (dens τ ω) := by
  unfold dens
  exact isFiniteMeasure_withDensity_ofReal (integrable_coord0 τ ω).hasFiniteIntegral

lemma dens_integral (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (φ : Belief Ω → ℝ) :
    ∫ s, φ s ∂(dens τ ω) = ∫ s, s.1 ω * φ s ∂τ := by
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul₀ ((meas_coord ω).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top))]
  congr 1; funext s
  rw [ENNReal.toReal_ofReal (coord_mem s ω).1, smul_eq_mul]

lemma bind_dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (β : ReportStrat Ω)
    (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ((dens τ ω).bind β.1 A).toReal = ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  have : ((dens τ ω).bind β.1 A).toReal =
      ∫ m, A.indicator (fun _ => (1:ℝ)) m ∂((dens τ ω).bind β.1) := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [this, comp_integral _ β _ (measurable_const.indicator hA) 1 (fun x => by
    by_cases hx : x ∈ A <;> simp [hx]), dens_integral]
  congr 1; funext s
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

variable (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
  (β : ReportStrat Ω)

noncomputable def nu (ω : Ω) : Measure (Belief Ω) :=
  ENNReal.ofReal α • dens τ ω + ENNReal.ofReal (1 - α) • (dens τ ω).bind β.1

instance nu_finite (ω : Ω) : IsFiniteMeasure (nu τ α β ω) := by
  haveI := β.2
  unfold nu
  haveI : IsFiniteMeasure ((dens τ ω).bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _
  have hfin : ∀ (c : ENNReal) (μ : Measure (Belief Ω)) [IsFiniteMeasure μ], c ≠ ⊤ →
      IsFiniteMeasure (c • μ) := fun c μ _ hc => ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  haveI := hfin (ENNReal.ofReal α) (dens τ ω) ENNReal.ofReal_ne_top
  haveI := hfin (ENNReal.ofReal (1 - α)) ((dens τ ω).bind β.1) ENNReal.ofReal_ne_top
  infer_instance

instance msgLaw_finite : IsFiniteMeasure (msgLaw τ α β) := by
  haveI := β.2
  unfold msgLaw
  haveI : IsFiniteMeasure (τ.bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp
  have hfin : ∀ (c : ENNReal) (μ : Measure (Belief Ω)) [IsFiniteMeasure μ], c ≠ ⊤ →
      IsFiniteMeasure (c • μ) := fun c μ _ hc => ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  haveI := hfin (ENNReal.ofReal α) τ ENNReal.ofReal_ne_top
  haveI := hfin (ENNReal.ofReal (1 - α)) (τ.bind β.1) ENNReal.ofReal_ne_top
  infer_instance

include hα

lemma nu_real (ω : Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (nu τ α β ω A).toReal = α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  haveI : IsFiniteMeasure ((dens τ ω).bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _
  unfold nu
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
    ENNReal.toReal_ofReal (by linarith [hα.2]), dens_apply τ ω A hA, bind_dens_apply τ ω β A hA]

omit hα in
lemma sum_coord (s : Belief Ω) : ∑ ω, s.1 ω = 1 := s.2.2

lemma nu_sum (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ∑ ω, (nu τ α β ω A).toReal = (msgLaw τ α β A).toReal := by
  haveI := β.2
  simp_rw [nu_real τ α hα β _ A hA]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, msgLaw_real τ α hα β A hA]
  have h1 : ∑ ω, ∫ s in A, s.1 ω ∂τ = (τ A).toReal := by
    rw [← integral_finsetSum _ fun ω _ => (integrable_coord0 τ ω).integrableOn]
    rw [show (fun s : Belief Ω => ∑ ω, s.1 ω) = fun _ => (1:ℝ) from funext sum_coord]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have h2 : ∑ ω, ∫ s, s.1 ω * (β.1 s A).toReal ∂τ = ∫ s, (β.1 s A).toReal ∂τ := by
    rw [← integral_finsetSum _ fun ω _ => ?_]
    · congr 1; funext s; rw [← Finset.sum_mul, sum_coord, one_mul]
    · refine Integrable.of_bound (((meas_coord ω).mul
        (β.1.measurable_coe hA).ennreal_toReal)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem s ω).1,
        abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 := (coord_mem s ω).2
      have h2 : (β.1 s A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one (μ := β.1 s) (s := A))
      nlinarith [ENNReal.toReal_nonneg (a := β.1 s A), (coord_mem s ω).1]
  rw [h1, h2]

lemma nu_ac (ω : Ω) : nu τ α β ω ≪ msgLaw τ α β := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h1 := nu_sum τ α hα β A hA
  rw [h0, ENNReal.toReal_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => ENNReal.toReal_nonneg)).1 h1 ω
    (Finset.mem_univ _)
  rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

omit hα in
noncomputable def pw (ω : Ω) (m : Belief Ω) : ℝ :=
  ((nu τ α β ω).rnDeriv (msgLaw τ α β) m).toReal

lemma pw_set (ω : Ω) (A : Set (Belief Ω)) :
    ∫ m in A, pw τ α β ω m ∂(msgLaw τ α β) = (nu τ α β ω A).toReal := by
  unfold pw
  rw [Measure.setIntegral_toReal_rnDeriv (nu_ac τ α hα β ω) A, measureReal_def]

omit hα in
lemma pw_int (ω : Ω) : Integrable (pw τ α β ω) (msgLaw τ α β) :=
  Measure.integrable_toReal_rnDeriv

omit hα in
lemma pw_meas (ω : Ω) : Measurable (pw τ α β ω) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma pw_sum : ∀ᵐ m ∂(msgLaw τ α β), ∑ ω, pw τ α β ω m = 1 := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ _ => (integrable_finset_sum _ fun ω _ => pw_int τ α β ω).integrableOn)
    (fun A _ _ => (integrable_const 1).integrableOn) fun A hA _ => ?_
  rw [integral_finsetSum _ fun ω _ => (pw_int τ α β ω).integrableOn]
  simp_rw [pw_set τ α hα β]
  rw [nu_sum τ α hα β A hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

omit hα in
instance bind_finite (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.bind β.1) := by
  haveI := β.2
  constructor
  rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
  simp only [measure_univ, lintegral_const, one_mul]
  exact measure_lt_top _ _

omit hα in
lemma abs_coord_mul {ω : Ω} (s : Belief Ω) (x B : ℝ) (hx : |x| ≤ B) : |s.1 ω * x| ≤ B := by
  rw [abs_mul, abs_of_nonneg (coord_mem s ω).1]
  have := abs_nonneg x
  nlinarith [(coord_mem s ω).2]

omit hα in
lemma abs_int_le (μ : Measure (Belief Ω)) [IsProbabilityMeasure μ] (f : Belief Ω → ℝ) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  simpa using this

lemma nu_integral (ω : Ω) (f : Belief Ω → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∫ m, f m ∂(nu τ α β ω) =
      α * ∫ s, s.1 ω * f s ∂τ + (1 - α) * ∫ s, s.1 ω * ∫ m, f m ∂(β.1 s) ∂τ := by
  haveI := β.2
  have hi1 : Integrable f (dens τ ω) := bdd_int _ f hf B hB
  have hi2 : Integrable f ((dens τ ω).bind β.1) := bdd_int _ f hf B hB
  unfold nu
  rw [integral_add_measure (hi1.smul_measure ENNReal.ofReal_ne_top)
    (hi2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2]), smul_eq_mul,
    smul_eq_mul, dens_integral, comp_integral _ β f hf B hB, dens_integral]

lemma payoff_eq (h : Belief Ω → Ω → ℝ) (hm : Measurable h) (B : ℝ)
    (hB : ∀ m ω, |h m ω| ≤ B) :
    payoffVg τ α β h = ∫ m, ∑ ω, pw τ α β ω m * h m ω ∂(msgLaw τ α β) := by
  haveI := β.2
  have hcm : ∀ ω, Measurable fun m => h m ω := fun ω => (measurable_pi_apply ω).comp hm
  haveI : ∀ ω, (nu τ α β ω).HaveLebesgueDecomposition (msgLaw τ α β) := fun ω =>
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hint : ∀ ω, Integrable (fun m => pw τ α β ω m * h m ω) (msgLaw τ α β) := fun ω =>
    (integrable_toReal_rnDeriv_mul_iff (nu_ac τ α hα β ω)).2
      (bdd_int _ _ (hcm ω) B (fun m => hB m ω))
  rw [integral_finsetSum _ fun ω _ => hint ω]
  have h2 : ∀ ω, ∫ m, pw τ α β ω m * h m ω ∂(msgLaw τ α β) = ∫ m, h m ω ∂(nu τ α β ω) := fun ω => by
    have := integral_rnDeriv_smul (μ := nu τ α β ω) (ν := msgLaw τ α β) (f := fun m => h m ω)
      (nu_ac τ α hα β ω)
    simpa [pw, smul_eq_mul] using this
  simp_rw [h2, nu_integral τ α hα β _ _ (hcm _) B (fun m => hB m _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold payoffVg dot
  have hinner : ∀ ω, Measurable fun s => ∫ m, h m ω ∂(β.1 s) := fun ω =>
    inner_meas β (fun p => h p.2 ω) ((hcm ω).comp measurable_snd)
  congr 2
  · exact integral_finsetSum (f := fun ω (s : Belief Ω) => s.1 ω * h s ω) _
      fun ω _ => bdd_int τ _ ((meas_coord ω).mul (hcm ω)) B (fun s => abs_coord_mul s _ B (hB s ω))
  · have : ∀ s : Belief Ω, ∫ m, ∑ ω, s.1 ω * h m ω ∂(β.1 s) = ∑ ω, s.1 ω * ∫ m, h m ω ∂(β.1 s) :=
      fun s => by
        rw [integral_finsetSum _ fun ω _ => (bdd_int _ _ (hcm ω) B (fun m => hB m ω)).const_mul _]
        simp_rw [integral_const_mul]
    simp_rw [this]
    exact integral_finsetSum (f := fun ω (s : Belief Ω) => s.1 ω * ∫ m, h m ω ∂(β.1 s)) _
      fun ω _ => bdd_int τ _ ((meas_coord ω).mul (hinner ω)) B
        (fun s => abs_coord_mul s _ B (abs_int_le _ _ B fun m => hB m ω))

lemma dotpv_int (h : Belief Ω → Ω → ℝ) (hm : Measurable h) (B : ℝ)
    (hB : ∀ m ω, |h m ω| ≤ B) :
    Integrable (fun m => ∑ ω, pw τ α β ω m * h m ω) (msgLaw τ α β) := by
  haveI : ∀ ω, (nu τ α β ω).HaveLebesgueDecomposition (msgLaw τ α β) := fun ω =>
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  exact integrable_finset_sum _ fun ω _ =>
    (integrable_toReal_rnDeriv_mul_iff (nu_ac τ α hα β ω)).2
      (bdd_int _ _ ((measurable_pi_apply ω).comp hm) B (fun m => hB m ω))

end Post

end T2


namespace T1
open RobustTrust L3 T2
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type} [Fintype Ω]

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma modK_minimax (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (β : ReportStrat Ω) (hβ : ∀ σ : AgentStrat D, payoffV D τ α β σ ≤ optValue D τ α)
    (M : Set (Belief Ω)) (hM : MeasurableSet M) (hτM : τ Mᶜ = 0) (σ' : AgentStrat D) :
    payoffV D τ α ⟨modK β.1 M hM τ, by haveI := β.2; exact modK_markov β.1 M hM τ⟩ σ' ≤
      optValue D τ α := by
  classical
  haveI := β.2
  have hW := lemma_2 D hD
  set h := stratProfile D σ'
  have hh : IsProfileMap D h := hW.2.2.1 σ'
  have hhi := profile_int D hD τ h hh
  set wb := ∫ t, h t ∂τ
  have hwb : wb ∈ feasibleProfiles D :=
    hW.2.1.integral_mem hW.1.isClosed (Filter.Eventually.of_forall fun t => hh.2 t) hhi
  set hb : Belief Ω → Ω → ℝ := M.piecewise h (fun _ => wb)
  have hhb : IsProfileMap D hb := ⟨hh.1.piecewise hM measurable_const, fun m => by
    by_cases hm : m ∈ M
    · simp only [hb, piecewise_eq_of_mem _ _ _ hm]; exact hh.2 m
    · simp only [hb, piecewise_eq_of_notMem _ _ _ hm]; exact hwb⟩
  obtain ⟨σ'', hσ''⟩ := hW.2.2.2 hb hhb
  have hprof : stratProfile D σ'' = hb := funext hσ''
  refine le_trans (le_of_eq ?_) (hβ σ'')
  unfold payoffV
  rw [hprof]
  congr 2
  · refine integral_congr_ae ?_
    have : ∀ᵐ s ∂τ, s ∈ M := by
      rw [ae_iff]; exact hτM
    filter_upwards [this] with s hs
    simp only [hb, h, piecewise_eq_of_mem _ _ _ hs]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only
    haveI : IsFiniteMeasure ((β.1 s Mᶜ) • τ) := ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    rw [modK_apply, integral_add_measure (dot_int D hD _ s h hh) (dot_int D hD _ s h hh),
      integral_smul_measure, dot_integral τ s h hhi,
      ← integral_add_compl hM (dot_int D hD _ s hb hhb)]
    congr 1
    · exact setIntegral_congr_fun hM fun m hm => by simp only [hb, piecewise_eq_of_mem _ _ _ hm, h]
    · rw [setIntegral_congr_fun hM.compl (g := fun _ => dot s.1 wb)
        (fun m hm => by simp only [hb, piecewise_eq_of_notMem _ _ _ hm]),
        setIntegral_const, measureReal_def, smul_eq_mul]

end

/-- the report `β**`: messages that `τ.bind β` puts on a `τ`-singular set are redrawn from `τ` -/
lemma beta_ac (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (β : ReportStrat Ω) :
    ∃ (M : Set (Belief Ω)) (hM : MeasurableSet M), τ Mᶜ = 0 ∧
      ∀ E : Set (Belief Ω), MeasurableSet E → τ Eᶜ = 0 →
        ∀ᵐ s ∂τ, modK β.1 M hM τ s Eᶜ = 0 := by
  haveI := β.2
  set ν := τ.bind β.1
  haveI : IsFiniteMeasure ν := bind_finite β τ
  haveI : ν.HaveLebesgueDecomposition τ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  obtain ⟨S, hS, hsing, hτS⟩ := (Measure.mutuallySingular_singularPart ν τ)
  refine ⟨S, hS, hτS, fun E hE hτE => ?_⟩
  have hlin : ∫⁻ s, modK β.1 S hS τ s Eᶜ ∂τ = 0 := by
    simp only [modK_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.restrict_apply hE.compl, hτE, mul_zero, add_zero]
    have h1 : ∫⁻ s, β.1 s (Eᶜ ∩ S) ∂τ = ν (Eᶜ ∩ S) :=
      (Measure.bind_apply (hE.compl.inter hS) β.1.aemeasurable).symm
    rw [h1]
    have hdec := Measure.haveLebesgueDecomposition_add ν τ
    rw [hdec, Measure.add_apply]
    have h2 : ν.singularPart τ (Eᶜ ∩ S) = 0 := measure_mono_null inter_subset_right hsing
    have h3 : τ.withDensity (ν.rnDeriv τ) (Eᶜ ∩ S) = 0 :=
      withDensity_absolutelyContinuous _ _ (measure_mono_null inter_subset_left hτE)
    rw [h2, h3, add_zero]
  have hm : Measurable fun s => modK β.1 S hS τ s Eᶜ :=
    Kernel.measurable_coe _ hE.compl
  exact (lintegral_eq_zero_iff hm).1 hlin

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma upc_lower (C : Set (Ω → ℝ)) (hC : IsMenu D C) (s : Belief Ω) :
    lowerSupp (upc D C) s = lowerSupp C s := by
  have hU := upc_menu D hD C hC
  have hsub : C ⊆ upc D C := fun w hw => ⟨hC.1 hw, w, hw, fun _ => le_rfl⟩
  apply le_antisymm
  · exact csInf_le_csInf (bdd_img s hU.2.2.1.isBounded).2 (hC.2.1.image _) (image_mono hsub)
  · refine le_csInf (hU.2.1.image _) ?_
    rintro _ ⟨v, ⟨-, w, hw, hwv⟩, rfl⟩
    exact (csInf_le (bdd_img s hC.2.2.1.isBounded).2 (mem_image_of_mem _ hw)).trans
      (dot_mono s w v hwv)

lemma upc_up (C : Set (Ω → ℝ)) : ∀ w ∈ upc D C, ∀ v ∈ feasibleProfiles D,
    (∀ ω, w ω ≤ v ω) → v ∈ upc D C := by
  rintro w ⟨-, w0, hw0, h0⟩ v hv hwv
  exact ⟨hv, w0, hw0, fun ω => (h0 ω).trans (hwv ω)⟩

lemma profile_congr (σ σ' : AgentStrat D) (m : Belief Ω) (h : ∀ θ, σ.1 (m, θ) = σ'.1 (m, θ)) :
    stratProfile D σ m = stratProfile D σ' m := by
  funext ω
  simp only [stratProfile, payoffProfile, privAt, Kernel.comap_apply, h]

lemma opt_wc (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) (σ : AgentStrat D) (hσ : IsOptimal D τ α σ) :
    worstCase D τ α σ = optValue D τ α := by
  haveI : IsProbabilityMeasure τ := hτ.1
  haveI := agent_nonempty D hD
  obtain ⟨Bu, hBu⟩ := unif_bound D hD
  have hb2 : BddAbove (range fun σ => worstCase D τ α σ) := ⟨Bu, by
    rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα _ Bu (hBu _ ((lemma_2 D hD).2.2.1 σ)))⟩
  exact le_antisymm (le_ciSup hb2 σ) (ciSup_le hσ)

lemma step1 (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) (hα0 : 0 < α) (σ : AgentStrat D) (hσ : IsOptimal D τ α σ) :
    ∃ (C : Set (Ω → ℝ)) (E : Set (Belief Ω)), IsMenu D C ∧
      (∀ w ∈ C, ∀ v ∈ feasibleProfiles D, (∀ ω, w ω ≤ v ω) → v ∈ C) ∧
      MeasurableSet E ∧ τ Eᶜ = 0 ∧ ∃ σb : AgentStrat D, IsOptimal D τ α σb ∧
      (∀ m ∈ E, ∀ θ, σb.1 (m, θ) = σ.1 (m, θ)) ∧
      ∀ m, stratProfile D σb m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (stratProfile D σb m) := by
  classical
  haveI : IsProbabilityMeasure τ := hτ.1
  haveI : Nonempty (Belief Ω) := ⟨μ₀⟩
  have hW := lemma_2 D hD
  set g := stratProfile D σ
  have hg : IsProfileMap D g := hW.2.2.1 σ
  have hK := hull_menu D hD g hg
  set C := upc D (profileHull g)
  have hC := upc_menu D hD _ hK
  have hKC : profileHull g ⊆ C := fun w hw => ⟨hK.1 hw, w, hw, fun _ => le_rfl⟩
  have hwc := opt_wc D hD μ₀ τ hτ α hα σ hσ
  have hchain : optValue D τ α ≤ menuValue τ α C := by
    rw [← hwc]
    exact (wcg_le_G D hD τ α hα g hg).trans (upc_value D hD _ hK τ α hα)
  have hCmax : ∀ C', IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C :=
    fun C' h => (G_le_opt D hD τ α hα C' h).trans hchain
  have hwcG : worstCaseG τ α g = optValue D τ α := hwc
  have hGeq : menuValue τ α C = worstCaseG τ α g :=
    le_antisymm ((G_le_opt D hD τ α hα C hC).trans hwcG.ge) (hwcG.le.trans hchain)
  rw [wcg_eq D hD τ α hα g hg] at hGeq
  unfold menuValue at hGeq
  set φ : Belief Ω → ℝ := fun s => upperSupp C s - dot s.1 (g s)
  have hφnn : ∀ s, 0 ≤ φ s := fun s => by
    have : dot s.1 (g s) ≤ upperSupp C s :=
      le_csSup (bdd_img s hC.2.2.1.isBounded).1
        (mem_image_of_mem _ (hKC (subset_closure (subset_convexHull ℝ _ (mem_range_self s)))))
    simp only [φ]; linarith
  have hupi : Integrable (upperSupp C) τ :=
    integrableOn_univ.1 ((upper_cont C hC.2.2.1).continuousOn.integrableOn_compact isCompact_univ)
  have hφi : Integrable φ τ := hupi.sub (diag_int D hD τ α hα g hg)
  have hint0 : ∫ s, α * φ s ∂τ = 0 := by
    have e : (fun s => α * φ s) = fun s => (α * upperSupp C s + (1 - α) * lowerSupp C s) -
        (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) := by
      funext s
      rw [show lowerSupp C s = lowerSupp (profileHull g) s from upc_lower D hD _ hK s]
      simp only [φ]; ring
    rw [e, integral_sub (menu_int D hD τ α hα C hC.2.2.1) (formula_int D hD τ α hα g hg), hGeq,
      sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun s => mul_nonneg hα0.le (hφnn s))
    (hφi.const_mul α)).1 hint0
  set E := {m : Belief Ω | dot m.1 (g m) = upperSupp C m}
  have hE : MeasurableSet E := measurableSet_eq_fun (meas_dot_diag g hg.1)
    (upper_cont C hC.2.2.1).measurable
  have hτE : τ Eᶜ = 0 := by
    have : ∀ᵐ s ∂τ, s ∈ E := by
      filter_upwards [hae] with s hs
      simp only [Pi.zero_apply, mul_eq_zero, hα0.ne', false_or, φ, sub_eq_zero] at hs
      exact hs.symm
    exact ae_iff.1 this
  obtain ⟨gs, hgs, hsel⟩ := L3.select D hD α hα C hC
  obtain ⟨σs, hσs⟩ := hW.2.2.2 gs hgs
  haveI := σ.2
  haveI := σs.2
  set σb : AgentStrat D := ⟨Kernel.piecewise (hE.prod MeasurableSet.univ) σ.1 σs.1, inferInstance⟩
  have hσbE : ∀ m ∈ E, ∀ θ, σb.1 (m, θ) = σ.1 (m, θ) := fun m hm θ => by
    simp [σb, Kernel.piecewise_apply, mem_prod, hm]
  have hσbN : ∀ m ∉ E, ∀ θ, σb.1 (m, θ) = σs.1 (m, θ) := fun m hm θ => by
    simp [σb, Kernel.piecewise_apply, mem_prod, hm]
  have hmax : ∀ m, stratProfile D σb m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (stratProfile D σb m) := by
    intro m
    by_cases hm : m ∈ E
    · rw [profile_congr D hD σb σ m (hσbE m hm)]
      refine ⟨hKC (subset_closure (subset_convexHull ℝ _ (mem_range_self m))), fun w hw => ?_⟩
      have : dot m.1 w ≤ upperSupp C m := le_csSup (bdd_img m hC.2.2.1.isBounded).1
        (mem_image_of_mem _ hw)
      have hm' : dot m.1 (g m) = upperSupp C m := hm
      show dot m.1 w ≤ dot m.1 (g m)
      linarith
    · rw [profile_congr D hD σb σs m (hσbN m hm), hσs m]
      exact hsel m
  refine ⟨C, E, hC, upc_up D hD _, hE, hτE, σb,
    (lemma_3 D hD μ₀ τ hτ α hα).2.2.2 C hC hCmax σb hmax, hσbE, hmax⟩

end

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma adv_of_minimax (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) (σ : AgentStrat D) (hσ : IsOptimal D τ α σ) (β : ReportStrat Ω)
    (hβ : payoffV D τ α β σ ≤ optValue D τ α) : IsAdversarial D τ α σ β := by
  haveI : IsProbabilityMeasure τ := hτ.1
  obtain ⟨Bu, hBu⟩ := unif_bound D hD
  have hbb : BddBelow (range fun β' => payoffV D τ α β' σ) := ⟨-Bu, by
    rintro _ ⟨β', rfl⟩
    have := payoffVg_abs D hD τ α hα (stratProfile D σ) Bu (hBu _ ((lemma_2 D hD).2.2.1 σ)) β'
    rw [abs_le] at this; exact this.1⟩
  intro β'
  rw [← opt_wc D hD μ₀ τ hτ α hα σ hσ] at hβ
  exact hβ.trans (ciInf_le hbb β')

lemma equiv_of (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) (σ σb : AgentStrat D) (hσ : IsOptimal D τ α σ)
    (hσb : IsOptimal D τ α σb) (E : Set (Belief Ω)) (hE : MeasurableSet E) (hτE : τ Eᶜ = 0)
    (hag : ∀ m ∈ E, ∀ θ, σb.1 (m, θ) = σ.1 (m, θ)) : Equivalent D τ α σ σb := by
  haveI : IsProbabilityMeasure τ := hτ.1
  obtain ⟨β, hβ, -⟩ := lemma_4 D hD μ₀ τ hτ α hα
  haveI := β.2
  obtain ⟨M, hM, hτM, hac⟩ := beta_ac τ β
  set β2 : ReportStrat Ω := ⟨modK β.1 M hM τ, modK_markov β.1 M hM τ⟩
  have hmin : ∀ σ' : AgentStrat D, payoffV D τ α β2 σ' ≤ optValue D τ α :=
    modK_minimax D hD τ α β hβ M hM hτM
  refine ⟨β2, β2, adv_of_minimax D hD μ₀ τ hτ α hα σ hσ β2 (hmin σ),
    adv_of_minimax D hD μ₀ τ hτ α hα σb hσb β2 (hmin σb), fun ω S hS => ?_⟩
  unfold outcomeProb
  have hEae : ∀ᵐ s ∂τ, s ∈ E := ae_iff.2 hτE
  refine integral_congr_ae ?_
  filter_upwards [hac E hE hτE, hEae] with s hs hsE
  have hmE : ∀ᵐ m ∂(β2.1 s), m ∈ E := ae_iff.2 hs
  congr 2
  · simp only [hag s hsE]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [hmE] with m hm
    simp only [hag m hm]

end

lemma dot_comb (x y w : Ω → ℝ) (a b : ℝ) : dot (a • x + b • y) w = a * dot x w + b * dot y w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma seg (T : Set (Belief Ω)) (hT : IsClosed T) (m μ : Belief Ω) (hm : m ∉ T) (hμ : μ ∈ T) :
    ∃ P ∈ T, ∃ t ∈ Icc (0:ℝ) 1, P.1 = (1 - t) • m.1 + t • μ.1 ∧ P ∈ visible T m := by
  set γ : ℝ → (Ω → ℝ) := fun t => (1 - t) • m.1 + t • μ.1
  have hγ : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  set T' : Set (Ω → ℝ) := Subtype.val '' T
  have hT' : IsClosed T' := (isClosed_stdSimplex ℝ Ω).isClosedEmbedding_subtypeVal.isClosedMap T hT
  set A := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ γ t ∈ T'}
  have hA : IsClosed A := isClosed_Icc.inter (hT'.preimage hγ)
  have h1 : (1:ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, ⟨μ, hμ, by simp [γ]⟩⟩
  have hbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set ts := sInf A
  have hts : ts ∈ A := hA.csInf_mem ⟨1, h1⟩ hbdd
  obtain ⟨P, hP, hPe⟩ := hts.2
  have hpos : 0 < ts := by
    rcases hts.1.1.eq_or_lt with h | h
    · exfalso; apply hm
      have : P = m := Subtype.ext (by rw [hPe]; simp [γ, ← h])
      exact this ▸ hP
    · exact h
  refine ⟨P, hP, ts, hts.1, hPe, hP, fun t ht0 ht1 q hq hqe => ?_⟩
  have hmem : t * ts ∈ A := by
    refine ⟨⟨mul_nonneg ht0 hts.1.1, ?_⟩, ⟨q, hq, ?_⟩⟩
    · nlinarith [hts.1.2]
    · rw [hqe, hPe]
      funext ω
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have := csInf_le hbdd hmem
  nlinarith

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma trs_of [Nonempty Ω] (σb : AgentStrat D) (C : Set (Ω → ℝ)) (hC : IsMenu D C)
    (hup : ∀ w ∈ C, ∀ v ∈ feasibleProfiles D, (∀ ω, w ω ≤ v ω) → v ∈ C)
    (hmax : ∀ m, stratProfile D σb m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (stratProfile D σb m)) :
    ∃ (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω), IsTRS D σb T P ∧ IsConnected T := by
  classical
  have hW := lemma_2 D hD
  set T := {μ : Belief Ω | ∃ w ∈ C, IsBayesOptimalProfile D μ w}
  have hconn : IsConnected T := bo_region_connected D hD C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2 hup
  have hTeq : T = {μ | upperSupp C μ = upperSupp (feasibleProfiles D) μ} := by
    ext μ; constructor
    · rintro ⟨w, hw, -, hbo⟩
      apply le_antisymm
      · exact csSup_le_csSup (bdd_img μ hW.1.isBounded).1 (hC.2.1.image _) (image_mono hC.1)
      · refine csSup_le (hC.2.1.mono hC.1 |>.image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        exact (hbo v hv).trans (le_csSup (bdd_img μ hC.2.2.1.isBounded).1 (mem_image_of_mem _ hw))
    · intro h
      obtain ⟨w, hw, hwmax⟩ := hC.2.2.1.exists_isMaxOn hC.2.1
        ((cont_dot_w μ).continuousOn (s := C))
      have hu : upperSupp C μ = dot μ.1 w := IsGreatest.csSup_eq
        ⟨mem_image_of_mem _ hw, by rintro _ ⟨v, hv, rfl⟩; exact hwmax hv⟩
      refine ⟨w, hw, hC.1 hw, fun v hv => ?_⟩
      have : dot μ.1 v ≤ upperSupp (feasibleProfiles D) μ :=
        le_csSup (bdd_img μ hW.1.isBounded).1 (mem_image_of_mem _ hv)
      simp only [mem_setOf_eq] at h
      linarith
  have hTc : IsClosed T := by
    rw [hTeq]; exact isClosed_eq (upper_cont C hC.2.2.1) (upper_cont _ hW.1)
  have hex : ∀ m, ∃ μ : Belief Ω, μ ∈ T ∧
      ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 (stratProfile D σb m) := by
    intro m
    set gm := stratProfile D σb m
    have hgW : gm ∈ feasibleProfiles D := ⟨privAt D σb m, rfl⟩
    have hpar : ¬ ∃ v ∈ feasibleProfiles D, ∀ ω, gm ω < v ω := by
      rintro ⟨v, hv, hlt⟩
      have hvC : v ∈ C := hup gm (hmax m).1 v hv fun ω => (hlt ω).le
      have h1 := (hmax m).2 v hvC
      obtain ⟨ω, -, hω⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ ω, (0:ℝ) < ∑ ω, m.1 ω by rw [m.2.2]; simp)
      have h2 : 0 < dot m.1 v - dot m.1 gm := by
        rw [dot_sub]
        exact Finset.sum_pos' (fun i _ => mul_nonneg (m.2.1 i) (by simp [(hlt i).le]))
          ⟨ω, Finset.mem_univ _, mul_pos hω (by simp [hlt ω])⟩
      linarith
    obtain ⟨σh, μ, hσh, hbo⟩ := (remark_2 D hD gm hgW).2 hpar
    have hb : ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 gm := fun v hv => by
      have := (bo_iff D hD μ σh).1 hbo v hv
      rwa [hσh] at this
    exact ⟨μ, ⟨gm, (hmax m).1, hgW, hb⟩, hb⟩
  have hpt : ∀ m, ∃ P : Belief Ω, P ∈ T ∧ (m ∈ T → P = m) ∧ (m ∉ T → P ∈ visible T m) ∧
      ∀ v ∈ feasibleProfiles D, dot P.1 v ≤ dot P.1 (stratProfile D σb m) := by
    intro m
    set gm := stratProfile D σb m
    by_cases hm : m ∈ T
    · obtain ⟨w, hw, -, hbo⟩ := hm
      exact ⟨m, ⟨w, hw, hC.1 hw, hbo⟩, fun _ => rfl, fun h => absurd ⟨w, hw, hC.1 hw, hbo⟩ h,
        fun v hv => (hbo v hv).trans ((hmax m).2 w hw)⟩
    · obtain ⟨μ, hμT, hμ⟩ := hex m
      obtain ⟨P, hP, t, ht, hPe, hvis⟩ := seg T hTc m μ hm hμT
      refine ⟨P, hP, fun h => absurd h hm, fun _ => hvis, fun v hv => ?_⟩
      obtain ⟨w0, hw0, -, hbo0⟩ := hP
      have h1 := hbo0 v hv
      have h2 : dot P.1 w0 ≤ dot P.1 gm := by
        rw [hPe, dot_comb, dot_comb]
        have a1 := (hmax m).2 w0 hw0
        have a2 := hμ w0 (hC.1 hw0)
        nlinarith [ht.1, ht.2]
      linarith
  choose Pf hPf using hpt
  refine ⟨T, Pf, ⟨hconn.nonempty, hTc.isCompact, fun m => (hPf m).1, fun m hm => ?_,
    fun m hm => ⟨(hPf m).2.2.1 hm, ?_⟩⟩, hconn⟩
  · refine (bo_iff D hD m _).2 fun v hv => ?_
    have := (hPf m).2.2.2 v hv
    rwa [(hPf m).2.1 hm] at this
  · exact (bo_iff D hD _ _).2 fun v hv => (hPf m).2.2.2 v hv

end

section
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma alpha0_bo (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) (hτ : IsAdviserInfo μ₀ τ)
    (σ : AgentStrat D) (hσ : IsOptimal D τ 0 σ) (m : Belief Ω) :
    IsBayesOptimal D μ₀ (privAt D σ m) := by
  haveI : IsProbabilityMeasure τ := hτ.1
  have hW := lemma_2 D hD
  obtain ⟨σh, hσh⟩ := bayes_optimal_exists D hD μ₀
  haveI := σh.2
  set σ0 : AgentStrat D := ⟨Kernel.comap σh.1 Prod.snd measurable_snd,
    Kernel.IsMarkovKernel.comap _ _⟩
  set w0 := payoffProfile D σh
  have hσ0 : ∀ m', stratProfile D σ0 m' = w0 := fun m' => by
    funext ω
    simp [stratProfile, payoffProfile, privAt, Kernel.comap_apply, σ0, w0]
  have hbary : ∀ w : Ω → ℝ, ∫ s, dot s.1 w ∂τ = dot μ₀.1 w := fun w => by
    unfold dot
    rw [integral_finsetSum _ fun ω _ => (integrable_coord0 τ ω).mul_const _]
    exact Finset.sum_congr rfl fun ω _ => by rw [integral_mul_const, hτ.2.2 ω]
  have hV0 : ∀ (β : ReportStrat Ω) (σ' : AgentStrat D), payoffV D τ 0 β σ' =
      ∫ s, ∫ m', dot s.1 (stratProfile D σ' m') ∂(β.1 s) ∂τ := fun β σ' => by
    simp [payoffV]
  haveI : Nonempty (ReportStrat Ω) := ⟨⟨Kernel.id, inferInstance⟩⟩
  have hwc0 : worstCase D τ 0 σ0 = dot μ₀.1 w0 := by
    have : ∀ β : ReportStrat Ω, payoffV D τ 0 β σ0 = dot μ₀.1 w0 := fun β => by
      haveI := β.2
      rw [hV0]; simp_rw [hσ0]; simp only [integral_const, probReal_univ, one_smul]
      exact hbary w0
    unfold worstCase; simp_rw [this]; exact ciInf_const
  obtain ⟨Bu, hBu⟩ := unif_bound D hD
  have hbb : BddBelow (range fun β' => payoffV D τ 0 β' σ) := ⟨-Bu, by
    rintro _ ⟨β', rfl⟩
    have := payoffVg_abs D hD τ 0 ⟨le_rfl, zero_le_one⟩ (stratProfile D σ) Bu
      (hBu _ (hW.2.2.1 σ)) β'
    rw [abs_le] at this; exact this.1⟩
  set βm : ReportStrat Ω := ⟨Kernel.const _ (Measure.dirac m), inferInstance⟩
  have hVm : payoffV D τ 0 βm σ = dot μ₀.1 (stratProfile D σ m) := by
    rw [hV0]
    simp only [βm, Kernel.const_apply, integral_dirac]
    exact hbary _
  have h1 : dot μ₀.1 w0 ≤ dot μ₀.1 (stratProfile D σ m) := by
    rw [← hwc0, ← hVm]
    exact (hσ σ0).trans (ciInf_le hbb βm)
  exact (bo_iff D hD μ₀ _).2 fun v hv => ((bo_iff D hD μ₀ σh).1 hσh v hv).trans h1

end

end T1

open RobustTrust T1 T2 L3 in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω),
          IsTRS D σ' T P ∧ IsConnected T ∧ Equivalent D τ α σ σ' := by
  haveI : IsProbabilityMeasure τ := hτ.1
  haveI : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := μ₀.2.2
    simp at this
  refine ⟨(exists_good D hD μ₀ τ hτ α hα).imp fun σ h => h.1, fun σ hσ => ?_⟩
  rcases hα.1.eq_or_lt with h0 | hpos
  · subst h0
    obtain ⟨β, hβ, -⟩ := lemma_4 D hD μ₀ τ hτ 0 hα
    have hadv := adv_of_minimax D hD μ₀ τ hτ 0 hα σ hσ β (hβ σ)
    refine ⟨σ, {μ₀}, fun _ => μ₀, ⟨singleton_nonempty _, isCompact_singleton,
      fun _ => rfl, fun m hm => ?_, fun m hm => ⟨⟨rfl, fun t ht0 ht1 q hq hqe => ?_⟩,
        alpha0_bo D hD μ₀ τ hτ σ hσ m⟩⟩, isConnected_singleton,
      β, β, hadv, hadv, fun _ _ _ => rfl⟩
    · rw [mem_singleton_iff] at hm; rw [hm]
      exact alpha0_bo D hD μ₀ τ hτ σ hσ _
    · rw [mem_singleton_iff] at hq; rw [hq] at hqe
      apply hm
      rw [mem_singleton_iff]
      apply Subtype.ext
      have h1 : (1 - t) • (μ₀.1 - m.1) = 0 := by
        have := hqe
        rw [smul_sub]
        funext ω
        have h := congrFun this ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      have h2 : μ₀.1 - m.1 = 0 := (smul_eq_zero.1 h1).resolve_left (by linarith)
      exact (sub_eq_zero.1 h2).symm
  · obtain ⟨C, E, hC, hup, hE, hτE, σb, hσb, hag, hmax⟩ := step1 D hD μ₀ τ hτ α hα hpos σ hσ
    obtain ⟨T, P, hTRS, hconn⟩ := trs_of D hD σb C hC hup hmax
    exact ⟨σb, T, P, hTRS, hconn, equiv_of D hD μ₀ τ hτ α hα σ σb hσ hσb E hE hτE hag⟩
