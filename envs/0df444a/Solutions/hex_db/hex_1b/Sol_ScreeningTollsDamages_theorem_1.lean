-- Prove2me | solution 1 for ScreeningTollsDamages.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:19:25.66583+00:00
-- url     : https://prove2.me/submissions/afe42446-acfe-4e30-b3b4-14da50b8f0b9

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Theorems.hex_04.hex_0d.Thm_ScreeningTollsDamages_Gen_rep
import Theorems.hex_11.hex_4e.Thm_ScreeningTollsDamages_Gen_toll_feasible
import Theorems.hex_2e.hex_98.Thm_ScreeningTollsDamages_Gen_efficiency
import Theorems.hex_58.hex_80.Thm_ScreeningTollsDamages_Gen_mc_exists
import Theorems.hex_b8.hex_87.Thm_ScreeningTollsDamages_Gen_core
import Theorems.hex_b8.hex_66.Thm_ScreeningTollsDamages_Gen_core_eq

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism

namespace ASMt1

lemma tsq_meas (L : ℝ) : MeasurableSet (typeSquare L) := by
  unfold typeSquare; exact measurableSet_Icc.prod measurableSet_Icc

lemma tsq_compact (L : ℝ) : IsCompact (typeSquare L) := by
  unfold typeSquare; exact isCompact_Icc.prod isCompact_Icc

lemma dens_int {L : ℝ} (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) (F : ℝ × ℝ → ℝ) :
    ∫ q, F q ∂(densityMeasure L g) = ∫ q in typeSquare L, g q.1 q.2 * F q := by
  unfold densityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀]
  · refine setIntegral_congr_fun (tsq_meas L) (fun q hq => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg0 q hq)]
  · exact ENNReal.measurable_ofReal.comp_aemeasurable (hgc.aemeasurable (tsq_meas L))
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

lemma closure_box {L : ℝ} (hL : 0 < L) :
    closure (Set.Ioo 0 L ×ˢ Set.Ioo 0 L) = typeSquare L := by
  rw [closure_prod_eq, closure_Ioo hL.ne]; rfl

lemma box_sub {L : ℝ} : Set.Ioo 0 L ×ˢ Set.Ioo 0 L ⊆ typeSquare L :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

lemma nonneg_of_interior {L : ℝ} (hL : 0 < L) (φ : ℝ × ℝ → ℝ)
    (hc : ContinuousOn φ (typeSquare L)) (hpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 ≤ φ p) :
    ∀ p ∈ typeSquare L, 0 ≤ φ p := by
  intro p hp
  have hp' : p ∈ closure (Set.Ioo 0 L ×ˢ Set.Ioo 0 L) := by rw [closure_box hL]; exact hp
  exact ContinuousWithinAt.closure_le (f := fun _ => (0 : ℝ)) hp' continuousWithinAt_const
    ((hc p hp).mono box_sub) hpos

lemma pw1 {L : ℝ} (hL : 0 < L) : PiecewiseCkOn 1 (fun _ => (1 : ℝ)) 0 L := by
  refine ⟨1, fun i => (i : ℝ) * L, ?_, by simp, by simp, ?_⟩
  · intro i j hij
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    simp only
    nlinarith
  · intro i
    exact ⟨fun _ => 1, contDiffOn_const, fun x _ => rfl⟩

lemma toll_A2 {L : ℝ} (hL : 0 < L) (cA cB : ℝ) : Assumption2 L (tollMech cA cB) :=
  ⟨fun _ _ => pw1 hL, fun _ _ => pw1 hL⟩

/-- supply bounds for the representation of a feasible mechanism -/
lemma supply_bounds {L : ℝ} (hL : 0 ≤ L) (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (hsA : 0 ≤ sA)
    (hsB : 0 ≤ sB) (M : Mechanism) (hM : M.Feasible (typeSquare L) μ sA sB) :
    μ {p | p ∈ typeSquare L ∧ M.util (0, p.2) (0, p.2) < M.util (p.1, 0) (p.1, 0)} ≤
        ENNReal.ofReal sA ∧
    μ {p | p ∈ typeSquare L ∧ M.util (p.1, 0) (p.1, 0) < M.util (0, p.2) (0, p.2)} ≤
        ENNReal.ofReal sB ∧
    μ {p | p ∈ typeSquare L ∧ 0 < max (M.util (p.1, 0) (p.1, 0)) (M.util (0, p.2) (0, p.2))} ≤
        ENNReal.ofReal (sA + sB) := by
  obtain ⟨hW, hIC, hIR, hA, hB⟩ := hM
  obtain ⟨hu, -, -, -, -, -, hgA, hgB, hpart⟩ := Gen.rep hL M hW hIC hIR
  refine ⟨le_trans (measure_mono ?_) hA, le_trans (measure_mono ?_) hB, ?_⟩
  · rintro p ⟨hp, hlt⟩; exact ⟨hp, hgA p hp hlt⟩
  · rintro p ⟨hp, hlt⟩; exact ⟨hp, hgB p hp hlt⟩
  · rw [ENNReal.ofReal_add hsA hsB]
    refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add hA hB))
    rintro p ⟨hp, hpos⟩
    rw [← hu p hp] at hpos
    have hne := hpart p hp hpos
    rcases hg : M.good p with _ | gd
    · exact absurd hg hne
    · cases gd
      · left; exact ⟨hp, hg⟩
      · right; exact ⟨hp, hg⟩

lemma mu_compl (f : ℝ → ℝ → ℝ) : densityMeasure 1 f (typeSquare 1)ᶜ = 0 := by
  unfold densityMeasure
  exact withDensity_absolutelyContinuous _ _
    (by rw [Measure.restrict_apply (tsq_meas 1).compl]; simp)

lemma ae_T (f : ℝ → ℝ → ℝ) : ∀ᵐ q ∂(densityMeasure 1 f), q ∈ typeSquare 1 := by
  rw [ae_iff]; exact mu_compl f

lemma mu_univ (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) : densityMeasure 1 f Set.univ = 1 := by
  obtain ⟨hpos, ⟨K, hK⟩, hint⟩ := hf
  unfold densityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal, hint, ENNReal.ofReal_one]
  · exact hK.continuousOn.integrableOn_compact (tsq_compact 1)
  · exact (ae_restrict_iff' (tsq_meas 1)).2 (ae_of_all _ (fun p hp => (hpos p hp).le))

lemma fin (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) : IsFiniteMeasure (densityMeasure 1 f) :=
  ⟨by rw [mu_univ f hf]; simp⟩

lemma util_eq (M : Mechanism) (q : ℝ × ℝ) : M.util q q =
    {q | M.good q = some Good.A}.indicator (fun q => M.qual q * q.1 - M.toll q) q +
    {q | M.good q = some Good.B}.indicator (fun q => M.qual q * q.2 - M.toll q) q := by
  rcases h : M.good q with _ | g
  · simp [Mechanism.util, Set.indicator, h]
  · cases g <;> simp [Mechanism.util, Set.indicator, h, value]

lemma paid_eq (M : Mechanism) (q : ℝ × ℝ) : M.paid q =
    {q | M.good q = some Good.A}.indicator (fun q => M.toll q) q +
    {q | M.good q = some Good.B}.indicator (fun q => M.toll q) q := by
  rcases h : M.good q with _ | g
  · simp [Mechanism.paid, Set.indicator, h]
  · cases g <;> simp [Mechanism.paid, Set.indicator, h]

lemma util_meas (M : Mechanism) (hW : M.WellFormed (typeSquare 1)) :
    Measurable fun q => M.util q q := by
  have : (fun q => M.util q q) = fun q =>
      {q | M.good q = some Good.A}.indicator (fun q => M.qual q * q.1 - M.toll q) q +
      {q | M.good q = some Good.B}.indicator (fun q => M.qual q * q.2 - M.toll q) q :=
    funext (util_eq M)
  rw [this]
  obtain ⟨-, ht, hq, hA, hB⟩ := hW
  exact (((hq.mul measurable_fst).sub ht).indicator hA).add
    (((hq.mul measurable_snd).sub ht).indicator hB)

lemma paid_meas (M : Mechanism) (hW : M.WellFormed (typeSquare 1)) :
    Measurable fun q => M.paid q := by
  have : (fun q => M.paid q) = fun q =>
      {q | M.good q = some Good.A}.indicator (fun q => M.toll q) q +
      {q | M.good q = some Good.B}.indicator (fun q => M.toll q) q :=
    funext (paid_eq M)
  rw [this]
  obtain ⟨-, ht, -, hA, hB⟩ := hW
  exact (ht.indicator hA).add (ht.indicator hB)

lemma bounds (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) μ sA sB) : ∀ q ∈ typeSquare 1,
    0 ≤ M.util q q ∧ M.util q q ≤ 1 ∧ 0 ≤ M.paid q ∧ M.paid q ≤ 1 := by
  obtain ⟨hW, -, hIR, -, -⟩ := hM
  intro q hq
  have hir := hIR q hq
  obtain ⟨ht0, hq0, hq1⟩ := hW.1 q hq
  have h1 := hq.1
  have h2 := hq.2
  rcases h : M.good q with _ | g
  · simp [Mechanism.util, Mechanism.paid, h]
  · cases g
    · simp only [Mechanism.util, Mechanism.paid, h, value] at hir ⊢
      refine ⟨hir, ?_, ht0, ?_⟩ <;> nlinarith [h1.1, h1.2]
    · simp only [Mechanism.util, Mechanism.paid, h, value] at hir ⊢
      refine ⟨hir, ?_, ht0, ?_⟩ <;> nlinarith [h2.1, h2.2]

lemma integ_bdd (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (F : ℝ × ℝ → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ q ∈ typeSquare 1, |F q| ≤ C) : Integrable F (densityMeasure 1 f) := by
  have := fin f hf
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [ae_T f] with q hq
  rw [Real.norm_eq_abs]; exact hC q hq

lemma integ_up (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB) :
    Integrable (fun q => M.util q q) (densityMeasure 1 f) ∧
      Integrable (fun q => M.paid q) (densityMeasure 1 f) := by
  have hb := bounds _ sA sB M hM
  refine ⟨integ_bdd f hf _ (util_meas M hM.1) 1 (fun q hq => ?_),
    integ_bdd f hf _ (paid_meas M hM.1) 1 (fun q hq => ?_)⟩
  · obtain ⟨a, b, -, -⟩ := hb q hq; rw [abs_le]; constructor <;> linarith
  · obtain ⟨-, -, a, b⟩ := hb q hq; rw [abs_le]; constructor <;> linarith

lemma pos_open (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (hOT : O ⊆ typeSquare 1) (hne : O.Nonempty) : 0 < densityMeasure 1 f O := by
  obtain ⟨hpos, ⟨K, hK⟩, -⟩ := hf
  have hOm := hO.measurableSet
  unfold densityMeasure
  rw [withDensity_apply _ hOm, Measure.restrict_restrict hOm, Set.inter_eq_left.2 hOT]
  refine pos_iff_ne_zero.2 (fun h0 => ?_)
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 p.2)) (volume.restrict O) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hK.continuousOn.mono hOT).aemeasurable hOm)
  rw [lintegral_eq_zero_iff' hmeas] at h0
  have hfalse : ∀ᵐ q ∂(volume.restrict O), False := by
    filter_upwards [h0, ae_restrict_mem hOm] with q hq hqO
    have := hpos q (hOT hqO)
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hq
    linarith
  rw [Filter.eventually_false_iff_eq_bot, ae_restrict_eq_bot] at hfalse
  exact (hO.measure_pos volume hne).ne' hfalse

lemma ahs_restrict (R : ℝ → ℝ → ℝ) (h : AntiHazardShape R (Set.Icc 0 1)) :
    AntiHazardShape R (Set.Ioo 0 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun o ho => (h1 o (Set.Ioo_subset_Icc_self ho)).mono Set.Ioo_subset_Icc_self,
    fun w hw => (h2 w (Set.Ioo_subset_Icc_self hw)).mono Set.Ioo_subset_Icc_self, ?_⟩
  rcases h3 with h3 | h3
  · left; exact fun o ho => (h3 o (Set.Ioo_subset_Icc_self ho)).mono Set.Ioo_subset_Icc_self
  · right
    exact fun w hw hw0 => (h3 w (Set.Ioo_subset_Icc_self hw) hw0).mono Set.Ioo_subset_Icc_self

lemma cA_lt_one (f : ℝ → ℝ → ℝ) (sA sB cA cB : ℝ) (hsA : 0 < sA)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) : cA < 1 := by
  by_contra h
  push Not at h
  have h0 : allocMass (densityMeasure 1 f) (typeSquare 1) (tollMech cA cB) Good.A = 0 := by
    unfold allocMass
    apply measure_mono_null _ measure_empty
    rintro q ⟨hq, hg⟩
    have hq1 := hq.1.2
    simp only [tollMech, tollChoice] at hg
    split_ifs at hg with h1 h2
    · linarith [h1.1]
    all_goals simp at hg
  rw [hmc.2.2.1] at h0
  exact (ENNReal.ofReal_pos.2 hsA).ne' h0

lemma cB_lt_one (f : ℝ → ℝ → ℝ) (sA sB cA cB : ℝ) (hsB : 0 < sB)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) : cB < 1 := by
  by_contra h
  push Not at h
  have h0 : allocMass (densityMeasure 1 f) (typeSquare 1) (tollMech cA cB) Good.B = 0 := by
    unfold allocMass
    apply measure_mono_null _ measure_empty
    rintro q ⟨hq, hg⟩
    have hq2 := hq.2.2
    simp only [tollMech, tollChoice] at hg
    split_ifs at hg with h1 h2
    all_goals first | (simp at hg; done) | linarith [h2.1]
  rw [hmc.2.2.2] at h0
  exact (ENNReal.ofReal_pos.2 hsB).ne' h0

lemma tie_null (f : ℝ → ℝ → ℝ) (cA cB : ℝ) :
    densityMeasure 1 f {q : ℝ × ℝ | q.1 - cA = q.2 - cB} = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 - cA = q.2 - cB} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hv : volume {q : ℝ × ℝ | q.1 - cA = q.2 - cB} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 - cA = q.2 - cB}) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 - cA = q.2 - cB} = {x - cA + cB} := by
        ext y
        change x - cA = y - cB ↔ y = x - cA + cB
        constructor <;> intro h <;> linarith
      rw [this, measure_singleton]
    exact (lintegral_congr (fun x => this x)).trans lintegral_zero
  unfold densityMeasure
  exact withDensity_absolutelyContinuous _ _
    (le_antisymm ((Measure.restrict_apply_le _ _).trans hv.le) bot_le)

lemma phi_eq (x y : ℝ) (h : max y 0 < x) : max (max x 0) (max y 0) = x := by
  have hx : 0 < x := lt_of_le_of_lt (le_max_right _ _) h
  rw [max_eq_left hx.le, max_eq_left h.le]

lemma phi_eq' (x y : ℝ) (h : max x 0 < y) : max (max x 0) (max y 0) = y := by
  have hy : 0 < y := lt_of_le_of_lt (le_max_right _ _) h
  rw [max_eq_left hy.le, max_eq_right h.le]

lemma subgrad_A (μ : Measure (ℝ × ℝ)) (sA sB cA cB : ℝ) (hcA : 0 ≤ cA) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) μ sA sB)
    (hUA : ∀ a ∈ Set.Icc (0 : ℝ) 1, M.util (a, 0) (a, 0) = max (a - cA) 0)
    (hUB : ∀ b ∈ Set.Icc (0 : ℝ) 1, M.util (0, b) (0, b) = max (b - cB) 0)
    (q : ℝ × ℝ) (hq : q ∈ typeSquare 1) (hg : M.good q = some Good.A)
    (hlt : max (q.2 - cB) 0 < q.1 - cA) : M.qual q = 1 ∧ M.toll q = cA := by
  obtain ⟨hW, hIC, hIR, -, -⟩ := hM
  obtain ⟨hu, -, -, -, -, -, -, -, -⟩ := Gen.rep zero_le_one M hW hIC hIR
  have hx : 0 < q.1 - cA := lt_of_le_of_lt (le_max_right _ _) hlt
  have hq1 := hq.1
  set a' := (q.1 + cA) / 2 with ha'
  have ha'I : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [ha']; linarith, by rw [ha']; linarith [hq1.2]⟩
  have hp : (a', (0 : ℝ)) ∈ typeSquare 1 := ⟨ha'I, ⟨le_refl 0, zero_le_one⟩⟩
  have hic := hIC (a', 0) hp q hq
  have huq := hu q hq
  rw [hUA q.1 hq.1, hUB q.2 hq.2, phi_eq _ _ hlt] at huq
  rw [hUA a' ha'I, max_eq_left (by rw [ha']; linarith : (0:ℝ) ≤ a' - cA)] at hic
  have e1 : M.util q q = M.qual q * q.1 - M.toll q := by simp [Mechanism.util, hg, value]
  have e2 : M.util (a', 0) q = M.qual q * a' - M.toll q := by simp [Mechanism.util, hg, value]
  rw [e1] at huq
  rw [e2] at hic
  obtain ⟨-, -, hq1'⟩ := hW.1 q hq
  have h3 : M.qual q * a' = (M.qual q * q.1 + M.qual q * cA) / 2 := by rw [ha']; ring
  have key : (1 - M.qual q) * (q.1 - cA) ≤ 0 := by nlinarith
  have hge : 1 - M.qual q ≤ 0 := by
    by_contra h; push Not at h; have := mul_pos h hx; linarith
  have hq1e : M.qual q = 1 := by linarith
  refine ⟨hq1e, ?_⟩
  rw [hq1e] at huq; linarith

lemma subgrad_B (μ : Measure (ℝ × ℝ)) (sA sB cA cB : ℝ) (hcB : 0 ≤ cB) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) μ sA sB)
    (hUA : ∀ a ∈ Set.Icc (0 : ℝ) 1, M.util (a, 0) (a, 0) = max (a - cA) 0)
    (hUB : ∀ b ∈ Set.Icc (0 : ℝ) 1, M.util (0, b) (0, b) = max (b - cB) 0)
    (q : ℝ × ℝ) (hq : q ∈ typeSquare 1) (hg : M.good q = some Good.B)
    (hlt : max (q.1 - cA) 0 < q.2 - cB) : M.qual q = 1 ∧ M.toll q = cB := by
  obtain ⟨hW, hIC, hIR, -, -⟩ := hM
  obtain ⟨hu, -, -, -, -, -, -, -, -⟩ := Gen.rep zero_le_one M hW hIC hIR
  have hx : 0 < q.2 - cB := lt_of_le_of_lt (le_max_right _ _) hlt
  have hq2 := hq.2
  set b' := (q.2 + cB) / 2 with hb'
  have hb'I : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [hb']; linarith, by rw [hb']; linarith [hq2.2]⟩
  have hp : ((0 : ℝ), b') ∈ typeSquare 1 := ⟨⟨le_refl 0, zero_le_one⟩, hb'I⟩
  have hic := hIC (0, b') hp q hq
  have huq := hu q hq
  rw [hUA q.1 hq.1, hUB q.2 hq.2, phi_eq' _ _ hlt] at huq
  rw [hUB b' hb'I, max_eq_left (by rw [hb']; linarith : (0:ℝ) ≤ b' - cB)] at hic
  have e1 : M.util q q = M.qual q * q.2 - M.toll q := by simp [Mechanism.util, hg, value]
  have e2 : M.util (0, b') q = M.qual q * b' - M.toll q := by simp [Mechanism.util, hg, value]
  rw [e1] at huq
  rw [e2] at hic
  obtain ⟨-, -, hq1'⟩ := hW.1 q hq
  have h3 : M.qual q * b' = (M.qual q * q.2 + M.qual q * cB) / 2 := by rw [hb']; ring
  have key : (1 - M.qual q) * (q.2 - cB) ≤ 0 := by nlinarith
  have hge : 1 - M.qual q ≤ 0 := by
    by_contra h; push Not at h; have := mul_pos h hx; linarith
  have hq1e : M.qual q = 1 := by linarith
  refine ⟨hq1e, ?_⟩
  rw [hq1e] at huq; linarith

lemma surplusA (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB)
    (hUA : ∀ a ∈ Set.Icc (0 : ℝ) 1, M.util (a, 0) (a, 0) = max (a - cA) 0)
    (hUB : ∀ b ∈ Set.Icc (0 : ℝ) 1, M.util (0, b) (0, b) = max (b - cB) 0) :
    densityMeasure 1 f ({q | q ∈ typeSquare 1 ∧ M.good q = some Good.A} \
      {q : ℝ × ℝ | q ∈ typeSquare 1 ∧ max (q.2 - cB) 0 < q.1 - cA}) = 0 := by
  have := fin f hf
  obtain ⟨hW, hIC, hIR, hA, -⟩ := hM
  obtain ⟨-, -, -, -, -, -, hgA, -, -⟩ := Gen.rep zero_le_one M hW hIC hIR
  set SA := {q | q ∈ typeSquare 1 ∧ M.good q = some Good.A} with hSA
  set StA := {q : ℝ × ℝ | q ∈ typeSquare 1 ∧ max (q.2 - cB) 0 < q.1 - cA} with hStA
  have hStm : MeasurableSet StA :=
    (tsq_meas 1).inter (measurableSet_lt (f := fun q : ℝ × ℝ => max (q.2 - cB) 0)
      (g := fun q : ℝ × ℝ => q.1 - cA) (by fun_prop) (by fun_prop))
  have hsub : StA ⊆ SA := by
    rintro q ⟨hq, hlt⟩
    refine ⟨hq, hgA q hq ?_⟩
    rw [hUA q.1 hq.1, hUB q.2 hq.2]
    have : 0 < q.1 - cA := lt_of_le_of_lt (le_max_right _ _) hlt
    rw [max_eq_left this.le]; exact hlt
  have hTA : ENNReal.ofReal sA ≤ densityMeasure 1 f StA := by
    rw [← hmc.2.2.1]
    calc allocMass (densityMeasure 1 f) (typeSquare 1) (tollMech cA cB) Good.A
        ≤ densityMeasure 1 f (StA ∪ {q : ℝ × ℝ | q.1 - cA = q.2 - cB}) := by
          apply measure_mono
          rintro q ⟨hq, hg⟩
          by_cases h1 : 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA
          · by_cases ht : q.1 - cA = q.2 - cB
            · right; exact ht
            · left; exact ⟨hq, max_lt (lt_of_le_of_ne h1.2 (fun h => ht h.symm)) h1.1⟩
          · exfalso
            simp only [tollMech, tollChoice, if_neg h1] at hg
            split_ifs at hg
            all_goals simp at hg
      _ ≤ densityMeasure 1 f StA + densityMeasure 1 f {q : ℝ × ℝ | q.1 - cA = q.2 - cB} :=
          measure_union_le _ _
      _ = densityMeasure 1 f StA := by rw [tie_null, add_zero]
  rw [measure_sdiff hsub hStm.nullMeasurableSet (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le ((show densityMeasure 1 f SA ≤ ENNReal.ofReal sA from hA).trans hTA)

lemma surplusB (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB)
    (hUA : ∀ a ∈ Set.Icc (0 : ℝ) 1, M.util (a, 0) (a, 0) = max (a - cA) 0)
    (hUB : ∀ b ∈ Set.Icc (0 : ℝ) 1, M.util (0, b) (0, b) = max (b - cB) 0) :
    densityMeasure 1 f ({q | q ∈ typeSquare 1 ∧ M.good q = some Good.B} \
      {q : ℝ × ℝ | q ∈ typeSquare 1 ∧ max (q.1 - cA) 0 < q.2 - cB}) = 0 := by
  have := fin f hf
  obtain ⟨hW, hIC, hIR, -, hB⟩ := hM
  obtain ⟨-, -, -, -, -, -, -, hgB, -⟩ := Gen.rep zero_le_one M hW hIC hIR
  set SB := {q | q ∈ typeSquare 1 ∧ M.good q = some Good.B} with hSB
  set StB := {q : ℝ × ℝ | q ∈ typeSquare 1 ∧ max (q.1 - cA) 0 < q.2 - cB} with hStB
  have hStm : MeasurableSet StB :=
    (tsq_meas 1).inter (measurableSet_lt (f := fun q : ℝ × ℝ => max (q.1 - cA) 0)
      (g := fun q : ℝ × ℝ => q.2 - cB) (by fun_prop) (by fun_prop))
  have hsub : StB ⊆ SB := by
    rintro q ⟨hq, hlt⟩
    refine ⟨hq, hgB q hq ?_⟩
    rw [hUA q.1 hq.1, hUB q.2 hq.2]
    have : 0 < q.2 - cB := lt_of_le_of_lt (le_max_right _ _) hlt
    rw [max_eq_left this.le]; exact hlt
  have hTB : ENNReal.ofReal sB ≤ densityMeasure 1 f StB := by
    rw [← hmc.2.2.2]
    apply measure_mono
    rintro q ⟨hq, hg⟩
    by_cases h1 : 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA
    · exfalso
      simp only [tollMech, tollChoice, if_pos h1] at hg
      simp at hg
    · by_cases h2 : 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB
      · exact ⟨hq, max_lt h2.2 h2.1⟩
      · exfalso
        simp only [tollMech, tollChoice, if_neg h1, if_neg h2] at hg
        simp at hg
  rw [measure_sdiff hsub hStm.nullMeasurableSet (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le ((show densityMeasure 1 f SB ≤ ENNReal.ofReal sB from hB).trans hTB)

lemma finish (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB)
    (hUA : ∀ a ∈ Set.Icc (0 : ℝ) 1, M.util (a, 0) (a, 0) = max (a - cA) 0)
    (hUB : ∀ b ∈ Set.Icc (0 : ℝ) 1, M.util (0, b) (0, b) = max (b - cB) 0) :
    ∀ᵐ q ∂(densityMeasure 1 f), M.good q = (tollMech cA cB).good q ∧
      (M.good q ≠ none → M.qual q = 1 ∧ M.toll q = (tollMech cA cB).toll q) := by
  have hnt := tie_null f cA cB
  have hsA0 := surplusA f hf sA sB cA cB hmc M hM hUA hUB
  have hsB0 := surplusB f hf sA sB cA cB hmc M hM hUA hUB
  obtain ⟨hW, hIC, hIR, -, -⟩ := id hM
  obtain ⟨-, -, -, -, -, -, hgA, hgB, -⟩ := Gen.rep zero_le_one M hW hIC hIR
  filter_upwards [ae_T f, measure_eq_zero_iff_ae_notMem.1 hnt,
    measure_eq_zero_iff_ae_notMem.1 hsA0, measure_eq_zero_iff_ae_notMem.1 hsB0]
    with q hq htie hqa hqb
  have hgood : (tollMech cA cB).good q = tollChoice cA cB q := rfl
  rw [hgood]
  have hga : M.good q = some Good.A → max (q.2 - cB) 0 < q.1 - cA := fun h => by
    by_contra hc; exact hqa ⟨⟨hq, h⟩, fun h' => hc h'.2⟩
  have hgb : M.good q = some Good.B → max (q.1 - cA) 0 < q.2 - cB := fun h => by
    by_contra hc; exact hqb ⟨⟨hq, h⟩, fun h' => hc h'.2⟩
  have htie' : q.1 - cA ≠ q.2 - cB := htie
  by_cases hA' : max (q.2 - cB) 0 < q.1 - cA
  · have hx : 0 < q.1 - cA := lt_of_le_of_lt (le_max_right _ _) hA'
    have hMA : M.good q = some Good.A := by
      apply hgA q hq
      rw [hUA q.1 hq.1, hUB q.2 hq.2, max_eq_left hx.le]; exact hA'
    have htc : tollChoice cA cB q = some Good.A := by
      unfold tollChoice; rw [if_pos ⟨hx, (le_max_left _ _).trans hA'.le⟩]
    obtain ⟨h1, h2⟩ := subgrad_A _ sA sB cA cB hmc.1 M hM hUA hUB
      q hq hMA hA'
    refine ⟨by rw [hMA, htc], fun _ => ⟨h1, ?_⟩⟩
    rw [h2]; simp only [tollMech, htc]
  · by_cases hB' : max (q.1 - cA) 0 < q.2 - cB
    · have hy : 0 < q.2 - cB := lt_of_le_of_lt (le_max_right _ _) hB'
      have hMB : M.good q = some Good.B := by
        apply hgB q hq
        rw [hUA q.1 hq.1, hUB q.2 hq.2, max_eq_left hy.le]; exact hB'
      have hn1 : ¬ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) := fun h =>
        absurd ((le_max_left _ _).trans_lt hB') (not_lt.2 h.2)
      have htc : tollChoice cA cB q = some Good.B := by
        unfold tollChoice; rw [if_neg hn1, if_pos ⟨hy, (le_max_left _ _).trans_lt hB'⟩]
      obtain ⟨h1, h2⟩ := subgrad_B _ sA sB cA cB hmc.2.1 M hM hUA hUB q hq hMB hB'
      refine ⟨by rw [hMB, htc], fun _ => ⟨h1, ?_⟩⟩
      rw [h2]; simp only [tollMech, htc]
    · have hA2 := not_lt.1 hA'
      have hB2 := not_lt.1 hB'
      rw [le_max_iff] at hA2 hB2
      have hxy : q.1 - cA ≤ 0 ∧ q.2 - cB ≤ 0 := by
        rcases hA2 with h | h <;> rcases hB2 with h' | h'
        · exact absurd (le_antisymm h h') htie'
        all_goals constructor <;> linarith
      have htc : tollChoice cA cB q = none := by
        unfold tollChoice
        rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]
      have hMn : M.good q = none := by
        rcases h : M.good q with _ | g
        · rfl
        · cases g
          · exact absurd (hga h) hA'
          · exact absurd (hgb h) hB'
      exact ⟨by rw [hMn, htc], fun h => absurd hMn h⟩

lemma tollpaid_eq (cA cB : ℝ) (q : ℝ × ℝ) (hq : q ∈ typeSquare 1) :
    (tollMech cA cB).paid q =
      {q | q ∈ typeSquare 1 ∧ (tollMech cA cB).good q = some Good.A}.indicator (fun _ => cA) q +
      {q | q ∈ typeSquare 1 ∧ (tollMech cA cB).good q = some Good.B}.indicator (fun _ => cB) q := by
  rcases h : tollChoice cA cB q with _ | g
  · simp [Mechanism.paid, tollMech, Set.indicator, h]
  · cases g <;> simp [Mechanism.paid, tollMech, Set.indicator, h, hq]

lemma tollA_bound (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB cA cB : ℝ) (hsA : 0 < sA)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB)
    (hP : ∀ᵐ p ∂(densityMeasure 1 f), p ∈ typeSquare 1 → max (p.2 - cB) 0 < p.1 - cA →
      M.good p = some Good.A ∧ M.qual p * p.1 = p.1) :
    ∀ q ∈ typeSquare 1, M.good q = some Good.A → M.toll q ≤ cA := by
  intro q hq hg
  by_contra hct
  push Not at hct
  have hcA1 := cA_lt_one f sA sB cA cB hsA hmc
  have hcA := hmc.1
  have hcB := hmc.2.1
  obtain ⟨hW, hIC, hIR, -, -⟩ := hM
  set t := M.toll q with ht
  set O : Set (ℝ × ℝ) := {p | max (p.2 - cB) 0 < p.1 - cA ∧ p.1 < t ∧ 0 < p.1 ∧ p.1 < 1 ∧
    0 < p.2 ∧ p.2 < 1} with hO
  have hOo : IsOpen O := by
    refine IsOpen.and (isOpen_lt ((continuous_snd.sub continuous_const).max continuous_const)
      (continuous_fst.sub continuous_const)) (IsOpen.and (isOpen_lt continuous_fst continuous_const)
      (IsOpen.and (isOpen_lt continuous_const continuous_fst) (IsOpen.and
      (isOpen_lt continuous_fst continuous_const) (IsOpen.and (isOpen_lt continuous_const
      continuous_snd) (isOpen_lt continuous_snd continuous_const)))))
  have hOT : O ⊆ typeSquare 1 := by
    rintro p ⟨-, -, h1, h2, h3, h4⟩; exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hne : O.Nonempty := by
    have hm1 : min t 1 ≤ t := min_le_left _ _
    have hm2 : min t 1 ≤ 1 := min_le_right _ _
    have hm3 : cA < min t 1 := lt_min hct hcA1
    set a := (cA + min t 1) / 2 with ha
    set b := min (1 / 2 : ℝ) ((a - cA) / 2) with hb
    have hb1 : b ≤ 1 / 2 := min_le_left _ _
    have hb2 : b ≤ (a - cA) / 2 := min_le_right _ _
    have hb3 : 0 < b := lt_min (by norm_num) (by rw [ha]; linarith)
    refine ⟨(a, b), max_lt (by simp only; linarith) (by simp only; rw [ha]; linarith), ?_, ?_, ?_,
      hb3, by linarith⟩ <;> simp only <;> rw [ha] <;> linarith
  have hpos := pos_open f ⟨hf.1, hf.2.1, hf.2.2⟩ O hOo hOT hne
  obtain ⟨p, hpO, hPp⟩ : ∃ p ∈ O, (p ∈ typeSquare 1 → max (p.2 - cB) 0 < p.1 - cA →
      M.good p = some Good.A ∧ M.qual p * p.1 = p.1) := by
    by_contra hcon
    exact hpos.ne' (measure_mono_null (fun p hpO hPp => hcon ⟨p, hpO, hPp⟩) (ae_iff.1 hP))
  obtain ⟨hgp, hqp⟩ := hPp (hOT hpO) hpO.1
  have hp1 : 0 < p.1 := hpO.2.2.1
  have hq1 : M.qual p = 1 := mul_right_cancel₀ hp1.ne' (by rw [hqp, one_mul])
  have hir := hIR p (hOT hpO)
  have hic := hIC q hq p (hOT hpO)
  simp only [Mechanism.util, hgp, hg, value, hq1, one_mul] at hir hic
  obtain ⟨-, hqq0, hqq1⟩ := hW.1 q hq
  have hqa := hq.1
  have : M.qual q * q.1 ≤ q.1 := by nlinarith [hqa.1]
  linarith [hpO.2.1]

lemma tollB_bound (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB cA cB : ℝ) (hsB : 0 < sB)
    (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) (M : Mechanism)
    (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB)
    (hP : ∀ᵐ p ∂(densityMeasure 1 f), p ∈ typeSquare 1 → max (p.1 - cA) 0 < p.2 - cB →
      M.good p = some Good.B ∧ M.qual p * p.2 = p.2) :
    ∀ q ∈ typeSquare 1, M.good q = some Good.B → M.toll q ≤ cB := by
  intro q hq hg
  by_contra hct
  push Not at hct
  have hcB1 := cB_lt_one f sA sB cA cB hsB hmc
  have hcA := hmc.1
  have hcB := hmc.2.1
  obtain ⟨hW, hIC, hIR, -, -⟩ := hM
  set t := M.toll q with ht
  set O : Set (ℝ × ℝ) := {p | max (p.1 - cA) 0 < p.2 - cB ∧ p.2 < t ∧ 0 < p.1 ∧ p.1 < 1 ∧
    0 < p.2 ∧ p.2 < 1} with hO
  have hOo : IsOpen O := by
    refine IsOpen.and (isOpen_lt ((continuous_fst.sub continuous_const).max continuous_const)
      (continuous_snd.sub continuous_const)) (IsOpen.and (isOpen_lt continuous_snd continuous_const)
      (IsOpen.and (isOpen_lt continuous_const continuous_fst) (IsOpen.and
      (isOpen_lt continuous_fst continuous_const) (IsOpen.and (isOpen_lt continuous_const
      continuous_snd) (isOpen_lt continuous_snd continuous_const)))))
  have hOT : O ⊆ typeSquare 1 := by
    rintro p ⟨-, -, h1, h2, h3, h4⟩; exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hne : O.Nonempty := by
    have hm1 : min t 1 ≤ t := min_le_left _ _
    have hm2 : min t 1 ≤ 1 := min_le_right _ _
    have hm3 : cB < min t 1 := lt_min hct hcB1
    set b := (cB + min t 1) / 2 with hb
    set a := min (1 / 2 : ℝ) ((b - cB) / 2) with ha
    have ha1 : a ≤ 1 / 2 := min_le_left _ _
    have ha2 : a ≤ (b - cB) / 2 := min_le_right _ _
    have ha3 : 0 < a := lt_min (by norm_num) (by rw [hb]; linarith)
    refine ⟨(a, b), max_lt (by simp only; linarith) (by simp only; rw [hb]; linarith), ?_, ha3,
      by linarith, ?_, ?_⟩ <;> simp only <;> rw [hb] <;> linarith
  have hpos := pos_open f ⟨hf.1, hf.2.1, hf.2.2⟩ O hOo hOT hne
  obtain ⟨p, hpO, hPp⟩ : ∃ p ∈ O, (p ∈ typeSquare 1 → max (p.1 - cA) 0 < p.2 - cB →
      M.good p = some Good.B ∧ M.qual p * p.2 = p.2) := by
    by_contra hcon
    exact hpos.ne' (measure_mono_null (fun p hpO hPp => hcon ⟨p, hpO, hPp⟩) (ae_iff.1 hP))
  obtain ⟨hgp, hqp⟩ := hPp (hOT hpO) hpO.1
  have hp2 : 0 < p.2 := hpO.2.2.2.2.1
  have hq1 : M.qual p = 1 := mul_right_cancel₀ hp2.ne' (by rw [hqp, one_mul])
  have hir := hIR p (hOT hpO)
  have hic := hIC q hq p (hOT hpO)
  simp only [Mechanism.util, hgp, hg, value, hq1, one_mul] at hir hic
  obtain ⟨-, hqq0, hqq1⟩ := hW.1 q hq
  have hqb := hq.2
  have : M.qual q * q.2 ≤ q.2 := by nlinarith [hqb.1]
  linarith [hpO.2.1]

lemma util_of_welfare (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB cA cB : ℝ) (hsA : 0 < sA)
    (hsB : 0 < sB) (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB)
    (M : Mechanism) (hM : M.Feasible (typeSquare 1) (densityMeasure 1 f) sA sB)
    (hWel : ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂(densityMeasure 1 f) ≤
      ∫ q, (M.util q q + M.paid q) ∂(densityMeasure 1 f)) :
    ∫ q, (tollMech cA cB).util q q ∂(densityMeasure 1 f) ≤
      ∫ q, M.util q q ∂(densityMeasure 1 f) := by
  set μ := densityMeasure 1 f with hμ
  have := fin f hf
  have htf := Gen.toll_feasible (L := 1) μ sA sB cA cB hmc
  obtain ⟨hiu, hip⟩ := integ_up f hf sA sB M hM
  obtain ⟨hitu, hitp⟩ := integ_up f hf sA sB _ htf.1
  have hcA := hmc.1
  have hcB := hmc.2.1
  set φ : ℝ × ℝ → ℝ := fun q => max (max (q.1 - cA) 0) (max (q.2 - cB) 0) with hφ
  have hφt : (fun q => (tollMech cA cB).util q q) = φ := funext htf.2
  have hφi : Integrable φ μ := by rw [← hφt]; exact hitu
  set SA := {q | q ∈ typeSquare 1 ∧ M.good q = some Good.A} with hSA
  set SB := {q | q ∈ typeSquare 1 ∧ M.good q = some Good.B} with hSB
  set TA := {q | q ∈ typeSquare 1 ∧ (tollMech cA cB).good q = some Good.A} with hTA
  set TB := {q | q ∈ typeSquare 1 ∧ (tollMech cA cB).good q = some Good.B} with hTB
  have hSAm : MeasurableSet SA := (tsq_meas 1).inter hM.1.2.2.2.1
  have hSBm : MeasurableSet SB := (tsq_meas 1).inter hM.1.2.2.2.2
  have hTAm : MeasurableSet TA := (tsq_meas 1).inter htf.1.1.2.2.2.1
  have hTBm : MeasurableSet TB := (tsq_meas 1).inter htf.1.1.2.2.2.2
  have hTAr : μ.real TA = sA := by
    rw [measureReal_def, show μ TA = ENNReal.ofReal sA from hmc.2.2.1, ENNReal.toReal_ofReal hsA.le]
  have hTBr : μ.real TB = sB := by
    rw [measureReal_def, show μ TB = ENNReal.ofReal sB from hmc.2.2.2, ENNReal.toReal_ofReal hsB.le]
  have hSAr : μ.real SA ≤ sA := ENNReal.toReal_le_of_le_ofReal hsA.le hM.2.2.2.1
  have hSBr : μ.real SB ≤ sB := ENNReal.toReal_le_of_le_ofReal hsB.le hM.2.2.2.2
  have hiA : Integrable (SA.indicator (fun _ => cA)) μ := (integrable_const cA).indicator hSAm
  have hiB : Integrable (SB.indicator (fun _ => cB)) μ := (integrable_const cB).indicator hSBm
  have hiTA : Integrable (TA.indicator (fun _ => cA)) μ := (integrable_const cA).indicator hTAm
  have hiTB : Integrable (TB.indicator (fun _ => cB)) μ := (integrable_const cB).indicator hTBm
  -- toll revenue
  have hRt : ∫ q, (tollMech cA cB).paid q ∂μ = sA * cA + sB * cB := by
    rw [integral_congr_ae (g := fun q => TA.indicator (fun _ => cA) q + TB.indicator (fun _ => cB) q)
      (by filter_upwards [ae_T f] with q hq; exact tollpaid_eq cA cB q hq),
      integral_add hiTA hiTB, integral_indicator_const _ hTAm, integral_indicator_const _ hTBm,
      hTAr, hTBr, smul_eq_mul, smul_eq_mul]
  have hWt : ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ =
      ∫ q, φ q ∂μ + (sA * cA + sB * cB) := by
    rw [integral_add hitu hitp, hRt, hφt]
  have hWm : ∫ q, (M.util q q + M.paid q) ∂μ = ∫ q, M.util q q ∂μ + ∫ q, M.paid q ∂μ :=
    integral_add hiu hip
  -- pointwise welfare bound
  set F1 : ℝ × ℝ → ℝ := fun q => φ q + SA.indicator (fun _ => cA) q + SB.indicator (fun _ => cB) q
    with hF1
  have hF1i : Integrable F1 μ := (hφi.add hiA).add hiB
  have hF1int : ∫ q, F1 q ∂μ = ∫ q, φ q ∂μ + μ.real SA * cA + μ.real SB * cB := by
    simp only [hF1]
    have h1 : Integrable (fun q => φ q + SA.indicator (fun _ => cA) q) μ := hφi.add hiA
    rw [integral_add h1 hiB, integral_add hφi hiA, integral_indicator_const _ hSAm,
      integral_indicator_const _ hSBm, smul_eq_mul, smul_eq_mul]
  have hpt : ∀ q ∈ typeSquare 1, M.util q q + M.paid q ≤ F1 q := by
    intro q hq
    obtain ⟨-, hqq0, hqq1⟩ := hM.1.1 q hq
    have h1 := hq.1
    have h2 := hq.2
    have hφ1 : q.1 - cA ≤ φ q := (le_max_left _ _).trans (le_max_left _ _)
    have hφ2 : q.2 - cB ≤ φ q := (le_max_left _ _).trans (le_max_right _ _)
    have hφ0 : 0 ≤ φ q := (le_max_right _ _).trans (le_max_left _ _)
    rcases h : M.good q with _ | g
    · simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB]; linarith
    · cases g
      · simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB, hq, value]
        nlinarith [h1.1]
      · simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB, hq, value]
        nlinarith [h2.1]
  have hdiff_nn : 0 ≤ᵐ[μ] (fun q => F1 q - (M.util q q + M.paid q)) := by
    filter_upwards [ae_T f] with q hq
    simp only [Pi.zero_apply]; linarith [hpt q hq]
  have hdiff_i : Integrable (fun q => F1 q - (M.util q q + M.paid q)) μ := hF1i.sub (hiu.add hip)
  have hdiff_int : ∫ q, (F1 q - (M.util q q + M.paid q)) ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hdiff_nn)
    have h2 : Integrable (fun q => M.util q q + M.paid q) μ := hiu.add hip
    rw [integral_sub hF1i h2, hF1int]
    have : μ.real SA * cA ≤ sA * cA := mul_le_mul_of_nonneg_right hSAr hcA
    have : μ.real SB * cB ≤ sB * cB := mul_le_mul_of_nonneg_right hSBr hcB
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_i).1 hdiff_int
  -- consequences on strict regions
  have hPA : ∀ᵐ p ∂μ, p ∈ typeSquare 1 → max (p.2 - cB) 0 < p.1 - cA →
      M.good p = some Good.A ∧ M.qual p * p.1 = p.1 := by
    filter_upwards [hzero] with p hp hpT hlt
    simp only [Pi.zero_apply] at hp
    have hφp : φ p = p.1 - cA := phi_eq _ _ hlt
    obtain ⟨-, hqq0, hqq1⟩ := hM.1.1 p hpT
    have h1 := hpT.1
    have h2 := hpT.2
    rcases h : M.good p with _ | g
    · exfalso
      simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB] at hp
      have := lt_of_le_of_lt (le_max_right _ _) hlt
      linarith
    · cases g
      · refine ⟨rfl, ?_⟩
        simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB, hpT, value] at hp
        nlinarith [h1.1]
      · exfalso
        simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB, hpT, value] at hp
        have := lt_of_le_of_lt (le_max_left _ _) hlt
        nlinarith [h2.1]
  have hPB : ∀ᵐ p ∂μ, p ∈ typeSquare 1 → max (p.1 - cA) 0 < p.2 - cB →
      M.good p = some Good.B ∧ M.qual p * p.2 = p.2 := by
    filter_upwards [hzero] with p hp hpT hlt
    simp only [Pi.zero_apply] at hp
    have hφp : φ p = p.2 - cB := phi_eq' _ _ hlt
    obtain ⟨-, hqq0, hqq1⟩ := hM.1.1 p hpT
    have h1 := hpT.1
    have h2 := hpT.2
    rcases h : M.good p with _ | g
    · exfalso
      simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB] at hp
      have := lt_of_le_of_lt (le_max_right _ _) hlt
      linarith
    · cases g
      · exfalso
        simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB, hpT, value] at hp
        have := lt_of_le_of_lt (le_max_left _ _) hlt
        nlinarith [h1.1]
      · refine ⟨rfl, ?_⟩
        simp [hF1, Mechanism.util, Mechanism.paid, Set.indicator, h, hSA, hSB, hpT, value] at hp
        nlinarith [h2.1]
  have htA := tollA_bound f hf sA sB cA cB hsA hmc M hM hPA
  have htB := tollB_bound f hf sA sB cA cB hsB hmc M hM hPB
  -- revenue comparison
  have hRm : ∫ q, M.paid q ∂μ ≤ sA * cA + sB * cB := by
    have hle : ∫ q, M.paid q ∂μ ≤
        ∫ q, (SA.indicator (fun _ => cA) q + SB.indicator (fun _ => cB) q) ∂μ := by
      apply integral_mono_ae hip (hiA.add hiB)
      filter_upwards [ae_T f] with q hq
      rcases h : M.good q with _ | g
      · simp [Mechanism.paid, Set.indicator, h, hSA, hSB]
      · cases g
        · simp [Mechanism.paid, Set.indicator, h, hSA, hSB, hq]; exact htA q hq h
        · simp [Mechanism.paid, Set.indicator, h, hSA, hSB, hq]; exact htB q hq h
    rw [integral_add hiA hiB, integral_indicator_const _ hSAm, integral_indicator_const _ hSBm,
      smul_eq_mul, smul_eq_mul] at hle
    have : μ.real SA * cA ≤ sA * cA := mul_le_mul_of_nonneg_right hSAr hcA
    have : μ.real SB * cB ≤ sB * cB := mul_le_mul_of_nonneg_right hSBr hcB
    linarith
  have hU := integral_add hitu hitp
  rw [hRt] at hU
  linarith

end ASMt1

open ASMt1 in
theorem solution (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hAH : AntiHazardCondition f) :
    ∃ cA cB : ℝ, IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB ∧
      IsOptimalIn (Assumption2 1) (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) γ
        (tollMech cA cB) ∧
      ∀ M : Mechanism,
        IsOptimalIn (Assumption2 1) (typeSquare 1) (densityMeasure 1 f) sA sB (fun _ => 1) γ M →
          ∀ᵐ q ∂(densityMeasure 1 f), M.good q = (tollMech cA cB).good q ∧
            (M.good q ≠ none → M.qual q = 1 ∧ M.toll q = (tollMech cA cB).toll q) := by
  obtain ⟨hsA, hsB, hsum⟩ := hs
  obtain ⟨hpos, ⟨K, hK⟩, hint⟩ := id hf
  have hgc := hK.continuousOn
  have hg0 : ∀ p ∈ typeSquare 1, 0 ≤ f p.1 p.2 := fun p hp => (hpos p hp).le
  have hgpos : ∀ p ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, 0 < f p.1 p.2 := fun p hp => hpos p (box_sub hp)
  obtain ⟨cA, cB, hmc⟩ :=
    Gen.mc_exists one_pos f hgc hg0 hgpos sA sB hsA hsB (by rw [hint]; exact hsum)
  set μ := densityMeasure 1 f with hμ
  have := fin f hf
  have htf := Gen.toll_feasible (L := 1) μ sA sB cA cB hmc
  have hRA : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, f t o) / f w o) (Set.Ioo 0 1) :=
    ahs_restrict _ hAH.1
  have hRB : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, f o t) / f o w) (Set.Ioo 0 1) :=
    ahs_restrict _ hAH.2
  have hUle : ∀ M : Mechanism, M.Feasible (typeSquare 1) μ sA sB →
      ∫ q, M.util q q ∂μ ≤ ∫ q, (tollMech cA cB).util q q ∂μ := by
    intro M hM
    obtain ⟨hu, hzero, hcA, hcB, hmA, hmB, -, -, -⟩ := Gen.rep zero_le_one M hM.1 hM.2.1 hM.2.2.1
    obtain ⟨hbA, hbB, hbP⟩ := supply_bounds zero_le_one _ sA sB hsA.le hsB.le M hM
    have hcore := Gen.core one_pos f f hgc hg0 hgpos hgc hg0 ⟨hRA.1, hRA.2.1⟩ ⟨hRB.1, hRB.2.1⟩
      sA sB cA cB hmc (fun a => M.util (a, 0) (a, 0)) (fun b => M.util (0, b) (0, b))
      hzero hzero hcA hcB hmA hmB hbA hbB hbP
    rw [hμ, dens_int f hgc hg0, dens_int f hgc hg0]
    calc ∫ q in typeSquare 1, f q.1 q.2 * M.util q q
        = ∫ q in typeSquare 1, f q.1 q.2 *
            max (M.util (q.1, 0) (q.1, 0)) (M.util (0, q.2) (0, q.2)) :=
          setIntegral_congr_fun (tsq_meas 1) (fun q hq => by rw [hu q hq])
      _ ≤ _ := hcore
      _ = _ := setIntegral_congr_fun (tsq_meas 1) (fun q _ => by rw [htf.2 q])
  have hWle : ∀ M : Mechanism, M.Feasible (typeSquare 1) μ sA sB →
      ∫ q, (M.util q q + M.paid q) ∂μ ≤
        ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ :=
    fun M hM => Gen.efficiency (L := 1) μ (mu_compl f) sA sB cA cB hmc M hM
  have hobj : ∀ M : Mechanism, M.Feasible (typeSquare 1) μ sA sB →
      wObjective μ (fun _ => 1) γ M =
        (1 - γ) * ∫ q, M.util q q ∂μ + γ * ∫ q, (M.util q q + M.paid q) ∂μ := by
    intro M hM
    obtain ⟨hi1, hi2⟩ := integ_up f hf sA sB M hM
    have hi3 : Integrable (fun q => γ * M.paid q) μ := hi2.const_mul γ
    unfold wObjective
    simp only [one_mul]
    rw [integral_add hi1 hi3, integral_const_mul, integral_add hi1 hi2]
    ring
  have hopt : ∀ M : Mechanism, M.Feasible (typeSquare 1) μ sA sB →
      wObjective μ (fun _ => 1) γ M ≤ wObjective μ (fun _ => 1) γ (tollMech cA cB) := by
    intro M hM
    rw [hobj M hM, hobj _ htf.1]
    have h1 := hUle M hM
    have h2 := hWle M hM
    have h3 : (1 - γ) * ∫ q, M.util q q ∂μ ≤ (1 - γ) * ∫ q, (tollMech cA cB).util q q ∂μ :=
      mul_le_mul_of_nonneg_left h1 (by linarith [hγ.2])
    have h4 : γ * ∫ q, (M.util q q + M.paid q) ∂μ ≤
        γ * ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ :=
      mul_le_mul_of_nonneg_left h2 hγ.1
    linarith
  refine ⟨cA, cB, hmc, ⟨toll_A2 one_pos cA cB, htf.1, fun M' _ hM' => hopt M' hM'⟩, ?_⟩
  rintro M ⟨-, hM, hmax⟩
  have h1 := hmax _ (toll_A2 one_pos cA cB) htf.1
  rw [hobj M hM, hobj _ htf.1] at h1
  have hUge : ∫ q, (tollMech cA cB).util q q ∂μ ≤ ∫ q, M.util q q ∂μ := by
    rcases lt_or_eq_of_le hγ.2 with hlt | heq
    · have h2 := hUle M hM
      have h3 := hWle M hM
      have h4 : γ * ∫ q, (M.util q q + M.paid q) ∂μ ≤
          γ * ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ :=
        mul_le_mul_of_nonneg_left h3 hγ.1
      by_contra hc
      push Not at hc
      have h5 : (1 - γ) * ∫ q, M.util q q ∂μ < (1 - γ) * ∫ q, (tollMech cA cB).util q q ∂μ :=
        mul_lt_mul_of_pos_left hc (by linarith)
      linarith
    · subst heq
      apply util_of_welfare f hf sA sB cA cB hsA hsB hmc M hM
      simpa using h1
  obtain ⟨hu, hzero, hcA, hcB, hmA, hmB, -, -, -⟩ := Gen.rep zero_le_one M hM.1 hM.2.1 hM.2.2.1
  obtain ⟨hbA, hbB, hbP⟩ := supply_bounds zero_le_one _ sA sB hsA.le hsB.le M hM
  have heq : ∫ p in typeSquare 1, f p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) ≤
      ∫ p in typeSquare 1, f p.1 p.2 *
        max (M.util (p.1, 0) (p.1, 0)) (M.util (0, p.2) (0, p.2)) := by
    calc ∫ p in typeSquare 1, f p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0)
        = ∫ q, (tollMech cA cB).util q q ∂μ := by
          rw [hμ, dens_int f hgc hg0]
          exact setIntegral_congr_fun (tsq_meas 1) (fun q _ => by rw [htf.2 q])
      _ ≤ ∫ q, M.util q q ∂μ := hUge
      _ = _ := by
          rw [hμ, dens_int f hgc hg0]
          exact setIntegral_congr_fun (tsq_meas 1) (fun q hq => by rw [hu q hq])
  obtain ⟨hUA, hUB⟩ := Gen.core_eq one_pos f hgc hg0 hgpos hRA hRB sA sB cA cB hmc
    (fun a => M.util (a, 0) (a, 0)) (fun b => M.util (0, b) (0, b)) hzero hzero hcA hcB hmA hmB
    hbA hbB hbP heq
  exact finish f hf sA sB cA cB hmc M hM hUA hUB
