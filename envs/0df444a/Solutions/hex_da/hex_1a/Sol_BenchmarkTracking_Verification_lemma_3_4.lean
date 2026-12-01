-- Prove2me | solution 1 for BenchmarkTracking.Verification.lemma_3_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:57.100364+00:00
-- url     : https://prove2.me/submissions/5c7716ea-1baf-4ecb-a63a-76655054f032
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Theorems.hex_a2.hex_11.Thm_ProbabilityTheory_IsBrownianReal_reflection
import Theorems.hex_49.hex_50.Thm_BenchmarkTracking_Verification_phi_C2

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.LFin

/-- countable dense subset of `[0,t]` containing `t` -/
def C (t : ℝ) : Set ℝ := {x | x ∈ Icc 0 t ∧ (x = t ∨ ∃ q : ℚ, (q : ℝ) = x)}

theorem C_countable (t : ℝ) : (C t).Countable := by
  have : C t ⊆ {t} ∪ range ((↑) : ℚ → ℝ) := by
    rintro x ⟨-, hx | ⟨q, rfl⟩⟩
    · left; exact hx
    · right; exact mem_range_self q
  exact ((countable_singleton t).union (countable_range _)).mono this

theorem sSup_image_C {g : ℝ → ℝ} {t : ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    sSup (g '' Icc 0 t) = sSup (g '' C t) := by
  rcases lt_or_ge t 0 with ht | ht
  · have h1 : Icc (0:ℝ) t = ∅ := Icc_eq_empty (not_le.mpr ht)
    have h2 : C t = ∅ := by
      ext x; simp only [C, mem_setOf_eq, h1, mem_empty_iff_false, false_and]
    rw [h1, h2]
  have hsub : C t ⊆ Icc 0 t := fun x hx => hx.1
  have htC : t ∈ C t := ⟨⟨ht, le_rfl⟩, Or.inl rfl⟩
  have hbdd : BddAbove (g '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  have hbddC : BddAbove (g '' C t) := hbdd.mono (image_mono hsub)
  apply le_antisymm
  · apply csSup_le (Nonempty.image _ (⟨t, ⟨ht, le_rfl⟩⟩ : (Icc (0:ℝ) t).Nonempty))
    rintro b ⟨x, hx, rfl⟩
    rcases hx.2.eq_or_lt with hxt | hxt
    · rw [hxt]; exact le_csSup hbddC (mem_image_of_mem g htC)
    · -- approximate x from the right by rationals in (x, t)
      have hseq : ∀ n : ℕ, ∃ q : ℚ, x < q ∧ (q : ℝ) < min (x + 1 / ((n : ℝ) + 1)) t := by
        intro n
        apply exists_rat_btwn
        apply lt_min _ hxt
        have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      choose q hq using hseq
      have hqC : ∀ n, (q n : ℝ) ∈ C t := fun n =>
        ⟨⟨by linarith [hx.1, (hq n).1], ((hq n).2.trans_le (min_le_right _ _)).le⟩,
          Or.inr ⟨q n, rfl⟩⟩
      have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
        have hup : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        · intro n; exact (hq n).1.le
        · intro n; exact ((hq n).2.trans_le (min_le_left _ _)).le
      have hlim' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Icc 0 t] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall (fun n => hsub (hqC n)))
      have hg' := ((hg x hx).tendsto).comp hlim'
      exact le_of_tendsto hg' (Eventually.of_forall
        (fun n => le_csSup hbddC (mem_image_of_mem g (hqC n))))
  · exact csSup_le_csSup hbdd (Nonempty.image _ (⟨t, htC⟩ : (C t).Nonempty)) (image_mono hsub)

/-- the regulator along a path, computed as a countable supremum -/
noncomputable def regPath (a : ℝ → ℝ → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  ⨆ i : C t, max (-(a i (w (i : ℝ).toNNReal))) 0

theorem regPath_measurable (a : ℝ → ℝ → ℝ) (ha : ∀ s, Measurable (a s)) (t : ℝ) :
    Measurable (fun w : ℝ≥0 → ℝ => regPath a w t) := by
  haveI : Countable (C t) := (C_countable t).to_subtype
  unfold regPath
  exact Measurable.iSup (fun i => (((ha i).comp (measurable_pi_apply _)).neg).max measurable_const)

theorem skorokhodReg_eq (a : ℝ → ℝ → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ)
    (hc : ContinuousOn (fun s => a s (w s.toNNReal)) (Icc 0 t)) :
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => a s (w s.toNNReal)) t = regPath a w t := by
  unfold RankBasedSDI.LoadBalancing.skorokhodReg regPath
  have hc' : ContinuousOn (fun s => max (-(a s (w s.toNNReal))) 0) (Icc 0 t) :=
    ContinuousOn.sup (ContinuousOn.neg hc) continuousOn_const
  rw [sSup_image_C hc', sSup_image']

theorem zext_mono {u : ℝ → ℝ} (hm : Monotone u) (h0 : ∀ t, 0 ≤ u t) :
    Monotone (fun t => if 0 ≤ t then u t else 0) := by
  intro a b hab
  dsimp only
  split_ifs with ha hb hb
  · exact hm hab
  · exact absurd (ha.trans hab) hb
  · exact h0 b
  · exact le_rfl

theorem zext_rc {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    ContinuousWithinAt (fun t => if 0 ≤ t then u t else 0) (Ici x) x := by
  rcases le_or_gt 0 x with hx | hx
  · apply (hu.continuousWithinAt (s := Ici x) (x := x)).congr
    · intro y hy; rw [if_pos (hx.trans hy)]
    · rw [if_pos hx]
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [if_neg (not_le.mpr hy)]

/-- running maximum of `g` on `[0, t ∨ 0]` -/
noncomputable def runMax (g : ℝ → ℝ) (t : ℝ) : ℝ := sSup (g '' Icc 0 (max t 0))

theorem runMax_eq' (g : ℝ → ℝ) (t : ℝ) :
    runMax g t = sSup ((fun u => g (u * max t 0)) '' Icc 0 1) := by
  unfold runMax
  rw [← image_image g (fun u => u * max t 0), image_mul_right_Icc zero_le_one (le_max_right t 0),
    zero_mul, one_mul]

theorem runMax_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (runMax g) := by
  have : runMax g = fun t => sSup ((fun u => g (u * max t 0)) '' Icc 0 1) := by
    funext t; exact runMax_eq' g t
  rw [this]
  apply isCompact_Icc.continuous_sSup
  show Continuous (fun p : ℝ × ℝ => g (p.2 * max p.1 0))
  exact hg.comp (continuous_snd.mul (continuous_fst.max continuous_const))

theorem runMax_mono {g : ℝ → ℝ} (hg : Continuous g) : Monotone (runMax g) := by
  intro a b hab
  unfold runMax
  apply csSup_le_csSup (isCompact_Icc.image hg).bddAbove
  · exact (nonempty_Icc.mpr (le_max_right a 0)).image g
  · exact image_mono (Icc_subset_Icc le_rfl (max_le_max hab le_rfl))

theorem reg_eq {g : ℝ → ℝ} (hg : Continuous g) (h t : ℝ) (ht : 0 ≤ t) :
    RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t = max (runMax g t - h) 0 := by
  unfold RankBasedSDI.LoadBalancing.skorokhodReg runMax
  rw [max_eq_left ht]
  have hfun : (fun s => max (-(h - g s)) 0) = (fun x => max (x - h) 0) ∘ g := by
    funext s; simp only [Function.comp, neg_sub]
  rw [hfun, image_comp]
  symm
  exact Monotone.map_csSup_of_continuousAt (f := fun x => max (x - h) 0) (A := g '' Icc 0 t)
    ((continuous_id.sub continuous_const).max continuous_const).continuousAt
    (fun a b hab => max_le_max (by linarith) le_rfl)
    ((nonempty_Icc.mpr ht).image g) (isCompact_Icc.image hg).bddAbove

theorem clamp_mono {h : ℝ} (hh : 0 ≤ h) :
    Monotone (fun x : ℝ => max x 0 - max (x - h) 0) := by
  intro a b hab
  dsimp only
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    rcases le_total (a - h) 0 with hah | hah <;> rcases le_total (b - h) 0 with hbh | hbh <;>
    simp only [max_eq_left, max_eq_right, ha, hb, hah, hbh] <;> linarith

theorem clamp_nonneg {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ max x 0 - max (x - h) 0 := by
  have : max (x - h) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
  linarith

/-- `ω ↦ ∫⁻ f(ω,t) dκ(ω)` is measurable for a kernel whose measures are all finite. -/
theorem lintegral_kernel_of_finite {Ω : Type*} [MeasurableSpace Ω] {β : Type*} [MeasurableSpace β] (κ : Kernel Ω β)
    (hκs : ∀ a, IsFiniteMeasure (κ a)) {f : Ω → β → ℝ≥0∞}
    (hf : Measurable (uncurry f)) : Measurable fun a => ∫⁻ b, f a b ∂κ a := by
  let F : ℕ → SimpleFunc (Ω × β) ℝ≥0∞ := SimpleFunc.eapprox (uncurry f)
  have h : ∀ a, ⨆ n, F n a = uncurry f a := SimpleFunc.iSup_eapprox_apply hf
  simp only [Prod.forall, uncurry_apply_pair] at h
  simp_rw [← h]
  have : ∀ a, (∫⁻ b, ⨆ n, F n (a, b) ∂κ a) = ⨆ n, ∫⁻ b, F n (a, b) ∂κ a := by
    intro a
    rw [lintegral_iSup]
    · exact fun n => (F n).measurable.comp measurable_prodMk_left
    · exact fun i j hij b => SimpleFunc.monotone_eapprox (uncurry f) hij _
  simp_rw [this]
  refine .iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun f => Measurable (fun (a : Ω) => ∫⁻ (b : β), f (a, b) ∂κ a)) ?_ ?_ (F n)
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    unfold Function.const
    simp_rw [lintegral_indicator_const_comp measurable_prodMk_left ht _]
    exact Measurable.const_mul (Kernel.measurable_kernel_prodMk_left_of_finite ht hκs) c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add :
      (fun a => ∫⁻ b, g₁ (a, b) + g₂ (a, b) ∂κ a) =
        (fun a => ∫⁻ b, g₁ (a, b) ∂κ a) + fun a => ∫⁻ b, g₂ (a, b) ∂κ a := by
      ext1 a
      rw [Pi.add_apply, lintegral_add_left (by fun_prop)]
    rw [h_add]
    exact Measurable.add hm₁ hm₂

theorem zeroExt_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℝ → ℝ} (hAm : ∀ t, Measurable fun ω => A ω t) (t : ℝ) :
    Measurable fun ω => zeroExt (A ω) t := by
  unfold zeroExt
  split_ifs
  · exact hAm t
  · exact measurable_const

/-- Measurability in `ω` of the pathwise Lebesgue–Stieltjes integral. -/
theorem stieltjesLIntegral_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℝ → ℝ}
    (hA : ∀ ω, Monotone (zeroExt (A ω)) ∧ ∀ x, ContinuousWithinAt (zeroExt (A ω)) (Ici x) x)
    (hAm : ∀ t, Measurable fun ω => A ω t)
    {f : Ω → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun ω => stieltjesLIntegral (A ω) (f ω) := by
  let S : Ω → StieltjesFunction ℝ := fun ω => StieltjesFunction.mk _ (hA ω).1 (hA ω).2
  have hS : ∀ ω, stieltjesLIntegral (A ω) (f ω) = ∫⁻ t in Ici 0, f ω t ∂(S ω).measure := by
    intro ω; unfold stieltjesLIntegral; rw [dif_pos (hA ω)]
  simp_rw [hS]
  -- truncation
  let g : Ω → ℝ → ℝ≥0∞ := fun ω => (Ici (0:ℝ)).indicator (f ω)
  have hg : Measurable (uncurry g) := by
    have : uncurry g = (fun p : Ω × ℝ => (Ici (0:ℝ)).indicator (fun _ => (1:ℝ≥0∞)) p.2 *
        uncurry f p) := by
      funext p; show (Ici (0:ℝ)).indicator (f p.1) p.2 = _
      by_cases hp : p.2 ∈ Ici (0:ℝ)
      · rw [indicator_of_mem hp, indicator_of_mem hp, one_mul]; rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
    rw [this]
    exact ((measurable_const.indicator measurableSet_Ici).comp measurable_snd).mul hf
  have hsup : ∀ ω, ∫⁻ t in Ici 0, f ω t ∂(S ω).measure =
      ⨆ N : ℕ, ∫⁻ t in Ioc (-1) (N : ℝ), g ω t ∂(S ω).measure := by
    intro ω
    rw [← lintegral_indicator measurableSet_Ici]
    have hmono : Monotone (fun N : ℕ => (Ioc (-1:ℝ) N).indicator (g ω)) := by
      intro m n hmn t
      show (Ioc (-1:ℝ) m).indicator (g ω) t ≤ (Ioc (-1:ℝ) n).indicator (g ω) t
      by_cases ht : t ∈ Ioc (-1:ℝ) m
      · have ht' : t ∈ Ioc (-1:ℝ) n := ⟨ht.1, ht.2.trans (by exact_mod_cast hmn)⟩
        rw [indicator_of_mem ht, indicator_of_mem ht']
      · rw [indicator_of_notMem ht]; exact zero_le
    have hmeas : ∀ N : ℕ, Measurable ((Ioc (-1:ℝ) N).indicator (g ω)) := by
      intro N
      exact (hg.comp measurable_prodMk_left).indicator measurableSet_Ioc
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup hmeas hmono]
    congr 1
    funext t
    by_cases ht : t ∈ Ici (0:ℝ)
    · obtain ⟨N, hN⟩ := exists_nat_ge t
      apply le_antisymm
      · apply le_iSup_of_le N
        have htN : t ∈ Ioc (-1:ℝ) N := ⟨by linarith [mem_Ici.mp ht], hN⟩
        rw [indicator_of_mem htN]
      · apply iSup_le; intro n
        by_cases htn : t ∈ Ioc (-1:ℝ) n
        · rw [indicator_of_mem htn]
        · rw [indicator_of_notMem htn]; exact zero_le
    · rw [indicator_of_notMem ht]
      symm; apply le_antisymm _ zero_le
      apply iSup_le; intro n
      by_cases htn : t ∈ Ioc (-1:ℝ) n
      · rw [indicator_of_mem htn]; simp only [g, indicator_of_notMem ht, le_refl]
      · rw [indicator_of_notMem htn]
  simp_rw [hsup]
  refine Measurable.iSup fun N => ?_
  -- the kernel of restricted Stieltjes measures
  have hfin : ∀ ω, IsFiniteMeasure ((S ω).measure.restrict (Ioc (-1) (N : ℝ))) := by
    intro ω
    exact isFiniteMeasure_restrict.mpr (by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hkm : Measurable (fun ω => (S ω).measure.restrict (Ioc (-1) (N : ℝ))) := by
    have hgen : (inferInstance : MeasurableSpace ℝ) =
        .generateFrom { s : Set ℝ | ∃ l u, l < u ∧ Ioc l u = s } := by
      rw [← borel_eq_generateFrom_Ioc ℝ]; exact BorelSpace.measurable_eq
    refine Measurable.measure_of_isPiSystem hgen (isPiSystem_Ioc id id) ?_ ?_
    · rintro s ⟨l, u, -, rfl⟩
      have : ∀ ω, (S ω).measure.restrict (Ioc (-1) (N : ℝ)) (Ioc l u) =
          ENNReal.ofReal (zeroExt (A ω) (u ⊓ N) - zeroExt (A ω) (l ⊔ -1)) := by
        intro ω
        rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, StieltjesFunction.measure_Ioc]
      simp_rw [this]
      exact ENNReal.measurable_ofReal.comp
        ((zeroExt_measurable hAm _).sub (zeroExt_measurable hAm _))
    · have : ∀ ω, (S ω).measure.restrict (Ioc (-1) (N : ℝ)) univ =
          ENNReal.ofReal (zeroExt (A ω) N - zeroExt (A ω) (-1)) := by
        intro ω
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, StieltjesFunction.measure_Ioc]
      simp_rw [this]
      exact ENNReal.measurable_ofReal.comp
        ((zeroExt_measurable hAm _).sub (zeroExt_measurable hAm _))
  let κ : Kernel Ω ℝ := ⟨fun ω => (S ω).measure.restrict (Ioc (-1) (N : ℝ)), hkm⟩
  exact lintegral_kernel_of_finite κ hfin hg

theorem bm_cont {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (i : Fin 3) (ω : Ω) :
    Continuous (fun s : ℝ => bm B i s ω) := by
  have h1 : Continuous (fun u : ℝ≥0 => B u ω i) := (PiLp.continuous_apply 2 _ i).comp (hc ω)
  exact h1.comp continuous_real_toNNReal

theorem stieltjes_ok {g : ℝ → ℝ} (hg : Continuous g) (h : ℝ) :
    Monotone (zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) ∧
      ∀ x, ContinuousWithinAt
        (zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t))
        (Ici x) x := by
  have e : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) =
      fun t => if 0 ≤ t then max (runMax g t - h) 0 else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg h t ht
    · rfl
  rw [e]
  exact ⟨zext_mono (fun a b hab => max_le_max (by linarith [runMax_mono hg hab]) le_rfl)
    (fun t => le_max_right _ _),
    zext_rc (((runMax_continuous hg).sub continuous_const).max continuous_const)⟩

/-- For `h₁ ≤ h₂` the Stieltjes measure of the regulator started at `h₁` is that of the regulator
started at `h₂` plus a measure of total mass at most `h₂ − h₁`. -/
theorem stieltjes_split {g : ℝ → ℝ} (hg : Continuous g) {h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂) :
    ∃ D : StieltjesFunction ℝ,
      (∀ f : ℝ → ℝ≥0∞,
        stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h₁ - g s) t) f =
        stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h₂ - g s) t) f +
          ∫⁻ t in Ici 0, f t ∂D.measure) ∧ D.measure (Ici 0) ≤ ENNReal.ofReal (h₂ - h₁) := by
  have hMc := runMax_continuous hg
  have hMm := runMax_mono hg
  set uD : ℝ → ℝ := fun t => max (runMax g t - h₁) 0 - max (runMax g t - h₂) 0 with huD
  have hcl : ∀ x : ℝ, max (x - h₂) 0 = max ((x - h₁) - (h₂ - h₁)) 0 := by
    intro x; ring_nf
  have uDm : Monotone uD := by
    intro a b hab
    simp only [huD, hcl]
    exact clamp_mono (by linarith) (by linarith [hMm hab])
  have uDc : Continuous uD :=
    ((hMc.sub continuous_const).max continuous_const).sub
      ((hMc.sub continuous_const).max continuous_const)
  have uDn : ∀ t, 0 ≤ uD t := fun t => by
    simp only [huD, hcl]; exact clamp_nonneg (by linarith) _
  have uDb : ∀ t, uD t ≤ h₂ - h₁ := fun t => by
    simp only [huD]
    rcases le_total (runMax g t - h₁) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (runMax g t - h₂) 0]
    · rw [max_eq_left h]; linarith [le_max_left (runMax g t - h₂) 0]
  let SD : StieltjesFunction ℝ :=
    StieltjesFunction.mk (fun t => if 0 ≤ t then uD t else 0) (zext_mono uDm uDn) (zext_rc uDc)
  refine ⟨SD, ?_, ?_⟩
  · intro f
    have P1 := stieltjes_ok hg h₁
    have P2 := stieltjes_ok hg h₂
    have hsum : StieltjesFunction.mk _ P1.1 P1.2 = StieltjesFunction.mk _ P2.1 P2.2 + SD := by
      ext t
      show zeroExt _ t = zeroExt _ t + (if 0 ≤ t then uD t else 0)
      unfold zeroExt
      split_ifs with ht
      · rw [reg_eq hg h₁ t ht, reg_eq hg h₂ t ht]; simp only [huD]; ring
      · simp
    unfold stieltjesLIntegral
    rw [dif_pos P1, dif_pos P2, hsum, StieltjesFunction.measure_add, Measure.restrict_add,
      lintegral_add_measure]
  · calc SD.measure (Ici 0) ≤ SD.measure (⋃ N : ℕ, Ioc (-1 : ℝ) N) := by
          apply measure_mono
          intro t ht
          obtain ⟨N, hN⟩ := exists_nat_ge t
          exact mem_iUnion.mpr ⟨N, by linarith [mem_Ici.mp ht], hN⟩
      _ = ⨆ N : ℕ, SD.measure (Ioc (-1 : ℝ) N) := by
          apply Monotone.measure_iUnion
          intro m n hmn; exact Ioc_subset_Ioc le_rfl (by exact_mod_cast hmn)
      _ ≤ ENNReal.ofReal (h₂ - h₁) := by
          apply iSup_le; intro N
          rw [StieltjesFunction.measure_Ioc]
          apply ENNReal.ofReal_le_ofReal
          show (if 0 ≤ (N:ℝ) then uD N else 0) - (if 0 ≤ (-1:ℝ) then uD (-1) else 0) ≤ h₂ - h₁
          rw [if_pos (Nat.cast_nonneg N), if_neg (by norm_num)]
          linarith [uDb N]

theorem exp_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (not_le.mp hab).le
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) := by
    have he : Real.exp (-(b-a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    apply mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) _ (by linarith) zero_le_one
    linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-a) * Real.exp (-(b - a)) = Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  rw [mul_sub, mul_one, h3, one_mul] at h2
  linarith

/-- closed form `R^r_s = max(r, m_s) − X_s` -/
theorem procR_closed {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    procR M ρ B r s ω =
      max r (runMax (fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω)) s) -
        -((M.alpha ^ 2 / 2 - ρ) * s + M.alpha * bm B 1 s ω) := by
  set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
  have hXc : Continuous X :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have hreg : regR M ρ B r s ω = max (runMax X s - r) 0 := by
    unfold regR
    rw [← reg_eq hXc r s hs]
    congr 1
    funext u; simp only [hX]; ring
  unfold procR
  rw [hreg]
  rcases le_total (runMax X s) r with h | h
  · rw [max_eq_right (by linarith : runMax X s - r ≤ 0), max_eq_left h]; ring
  · rw [max_eq_left (by linarith : 0 ≤ runMax X s - r), max_eq_right h]; ring

theorem procR_nonneg {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ procR M ρ B r s ω := by
  rw [procR_closed M ρ hc ω r hs]
  set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
  have hXc : Continuous X :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
  have : X s ≤ runMax X s := by
    unfold runMax
    rw [max_eq_left hs]
    exact le_csSup (isCompact_Icc.image hXc).bddAbove (mem_image_of_mem X ⟨hs, le_rfl⟩)
  show 0 ≤ max r (runMax X s) - X s
  linarith [le_max_right r (runMax X s)]

theorem procR_lip {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) (r₁ r₂ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |procR M ρ B r₁ s ω - procR M ρ B r₂ s ω| ≤ |r₁ - r₂| := by
  rw [procR_closed M ρ hc ω r₁ hs, procR_closed M ρ hc ω r₂ hs, sub_sub_sub_cancel_right]
  exact abs_max_sub_max_le_abs _ _ _

theorem procR_mono' {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {s : ℝ}
    (hs : 0 ≤ s) : procR M ρ B r₁ s ω ≤ procR M ρ B r₂ s ω := by
  rw [procR_closed M ρ hc ω r₁ hs, procR_closed M ρ hc ω r₂ hs]
  linarith [max_le_max h (le_refl (runMax (fun u => -((M.alpha ^ 2 / 2 - ρ) * u +
    M.alpha * bm B 1 u ω)) s))]

/-- the integrand bounds: for `0 ≤ r₁ ≤ r₂`, `f_{r₂} ≤ f_{r₁} ≤ f_{r₂} + (r₂ − r₁)` on `s ≥ 0` -/
theorem integrand_bounds {d : ℕ} (M : Params d) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h : r₁ ≤ r₂)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₂ s ω)) ≤
        ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₁ s ω)) ∧
      ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₁ s ω)) ≤
        ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r₂ s ω)) + ENNReal.ofReal (r₂ - r₁) := by
  have m := procR_mono' M ρ hc ω h hs
  have n1 := procR_nonneg M ρ hc ω r₁ hs
  have n2 := procR_nonneg M ρ hc ω r₂ hs
  have l := procR_lip M ρ hc ω r₁ r₂ hs
  constructor
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    have e := exp_lip (a := ρ * s + procR M ρ B r₁ s ω) (b := ρ * s + procR M ρ B r₂ s ω)
      (by positivity) (by positivity)
    have e1 : -(ρ * s + procR M ρ B r₁ s ω) = -ρ * s - procR M ρ B r₁ s ω := by ring
    have e2 : -(ρ * s + procR M ρ B r₂ s ω) = -ρ * s - procR M ρ B r₂ s ω := by ring
    rw [e1, e2] at e
    have : |ρ * s + procR M ρ B r₁ s ω - (ρ * s + procR M ρ B r₂ s ω)| ≤ r₂ - r₁ := by
      rw [show ρ * s + procR M ρ B r₁ s ω - (ρ * s + procR M ρ B r₂ s ω) =
        procR M ρ B r₁ s ω - procR M ρ B r₂ s ω by ring]
      rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr h : (0:ℝ) ≤ r₂ - r₁)] at l
      exact l
    linarith [(abs_le.mp (e.trans this)).2]

theorem bm_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ t, Measurable (B t)) (i : Fin 3) (s : ℝ) : Measurable (fun ω => bm B i s ω) :=
  (PiLp.continuous_apply 2 _ i).measurable.comp (hm _)

theorem path_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ t, Measurable (B t)) (i : Fin 3) : Measurable (fun ω (u : ℝ≥0) => B u ω i) :=
  measurable_pi_lambda _ (fun u => (PiLp.continuous_apply 2 _ i).measurable.comp (hm u))

theorem regG_meas {d : ℕ} (M : Params d) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (h t : ℝ) :
    Measurable (fun ω => regG M B h t ω) := by
  set aG : ℝ → ℝ → ℝ := fun s x => h - M.muB * s - M.sigmaB * x with haG
  have e : (fun ω => regG M B h t ω) =
      (fun w => regPath aG w t) ∘ (fun ω (u : ℝ≥0) => B u ω 0) := by
    funext ω
    simp only [Function.comp, regG, bm]
    exact skorokhodReg_eq aG (fun u => B u ω 0) t (Continuous.continuousOn (by
      simp only [haG]; exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (bm_cont hc 0 ω))))
  rw [e]
  exact (regPath_measurable aG (fun s => by simp only [haG]; fun_prop) t).comp (path_meas hm 0)

theorem procR_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r s : ℝ) :
    Measurable (fun ω => procR M ρ B r s ω) := by
  set aR : ℝ → ℝ → ℝ := fun s x => r + (M.alpha ^ 2 / 2 - ρ) * s + M.alpha * x with haR
  have e : (fun ω => regR M ρ B r s ω) =
      (fun w => regPath aR w s) ∘ (fun ω (u : ℝ≥0) => B u ω 1) := by
    funext ω; simp only [Function.comp, regR, bm]
    exact skorokhodReg_eq aR (fun u => B u ω 1) s (Continuous.continuousOn (by
      simp only [haR]; exact (continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (bm_cont hc 1 ω))))
  have hreg : Measurable (fun ω => regR M ρ B r s ω) := by
    rw [e]
    exact (regPath_measurable aR (fun s => by simp only [haR]; fun_prop) s).comp (path_meas hm 1)
  unfold procR
  exact Measurable.add (Measurable.add measurable_const ((bm_meas hm 1 s).const_mul _)) hreg

/-- the integrand `e^{−ρs − R^r_s}` of (3.13) -/
noncomputable def fR {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω))

theorem stieltjes_congr {A : ℝ → ℝ} {f₁ f₂ : ℝ → ℝ≥0∞} (h : ∀ t, 0 ≤ t → f₁ t = f₂ t) :
    stieltjesLIntegral A f₁ = stieltjesLIntegral A f₂ := by
  unfold stieltjesLIntegral; split_ifs with hA
  · exact setLIntegral_congr_fun measurableSet_Ici (fun t ht => h t ht)
  · rfl

theorem F_meas {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (r h : ℝ) :
    Measurable (fun ω => stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω)) := by
  have e1 : (fun ω => stieltjesLIntegral (fun s => regG M B h s ω) (fR M ρ B r ω)) =
      fun ω => stieltjesLIntegral (fun s => regG M B h s ω)
        (fun t => ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
    funext ω
    apply stieltjes_congr
    intro t ht
    simp only [fR, max_eq_left ht]
  rw [e1]
  have hgc : ∀ ω, Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) := fun ω =>
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  apply stieltjesLIntegral_measurable
  · intro ω
    have hp : (fun t => regG M B h t ω) = fun t => RankBasedSDI.LoadBalancing.skorokhodReg
        (fun s => h - (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) s) t := by
      funext t; unfold regG; congr 1; funext u; ring
    rw [hp]
    exact stieltjes_ok (hgc ω) h
  · intro t; exact regG_meas M hm hc h t
  · have hu : Measurable (uncurry fun (t : ℝ) ω =>
        ENNReal.ofReal (Real.exp (-ρ * t - procR M ρ B r (max t 0) ω))) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro ω
        set X : ℝ → ℝ := fun u => -((M.alpha ^ 2 / 2 - ρ) * u + M.alpha * bm B 1 u ω) with hX
        have hXc : Continuous X :=
          ((continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 1 ω))).neg
        have e : (fun t : ℝ => procR M ρ B r (max t 0) ω) =
            fun t => max r (runMax X (max t 0)) - X (max t 0) := by
          funext t; exact procR_closed M ρ hc ω r (le_max_right t 0)
        have hc2 : Continuous (fun t : ℝ => procR M ρ B r (max t 0) ω) := by
          rw [e]
          exact (continuous_const.max ((runMax_continuous hXc).comp
            (continuous_id.max continuous_const))).sub (hXc.comp (continuous_id.max continuous_const))
        exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).sub hc2))
      · intro t
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.sub (procR_meas M ρ hm hc r (max t 0))))
    exact hu.comp measurable_swap

/-- Stieltjes integral comparison: for a continuous path `g`, the regulator with initial value
`h ≥ 0` has a smaller Lebesgue–Stieltjes measure than the regulator with initial value `0`. -/
theorem stieltjes_le {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 ≤ h)
    {f₁ f₂ : ℝ → ℝ≥0∞} (hf : ∀ s, 0 ≤ s → f₁ s ≤ f₂ s) :
    stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) f₁ ≤
      stieltjesLIntegral (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)
        f₂ := by
  set Mg := runMax g with hMg
  have hMc : Continuous Mg := runMax_continuous hg
  have hMm : Monotone Mg := runMax_mono hg
  set uh : ℝ → ℝ := fun t => max (Mg t - h) 0 with huh
  set u0 : ℝ → ℝ := fun t => max (Mg t - 0) 0 with hu0
  set uD : ℝ → ℝ := fun t => max (Mg t) 0 - max (Mg t - h) 0 with huD
  have ehz : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t) =
      fun t => if 0 ≤ t then uh t else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg h t ht
    · rfl
  have e0z : zeroExt (fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t) =
      fun t => if 0 ≤ t then u0 t else 0 := by
    funext t; unfold zeroExt; split_ifs with ht
    · exact reg_eq hg 0 t ht
    · rfl
  have uhm : Monotone uh := fun a b hab => max_le_max (by linarith [hMm hab]) le_rfl
  have u0m : Monotone u0 := fun a b hab => max_le_max (by linarith [hMm hab]) le_rfl
  have uDm : Monotone uD := fun a b hab => clamp_mono hh (hMm hab)
  have uhc : Continuous uh := (hMc.sub continuous_const).max continuous_const
  have u0c : Continuous u0 := (hMc.sub continuous_const).max continuous_const
  have uDc : Continuous uD :=
    (hMc.max continuous_const).sub ((hMc.sub continuous_const).max continuous_const)
  have Ph : Monotone (zeroExt (fun t =>
      RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) ∧
      ∀ x, ContinuousWithinAt (zeroExt (fun t =>
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => h - g s) t)) (Ici x) x := by
    rw [ehz]; exact ⟨zext_mono uhm (fun t => le_max_right _ _), zext_rc uhc⟩
  have P0 : Monotone (zeroExt (fun t =>
      RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)) ∧
      ∀ x, ContinuousWithinAt (zeroExt (fun t =>
        RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - g s) t)) (Ici x) x := by
    rw [e0z]; exact ⟨zext_mono u0m (fun t => le_max_right _ _), zext_rc u0c⟩
  let SD : StieltjesFunction ℝ :=
    StieltjesFunction.mk (fun t => if 0 ≤ t then uD t else 0)
      (zext_mono uDm (fun t => clamp_nonneg hh _)) (zext_rc uDc)
  have hsum : StieltjesFunction.mk _ P0.1 P0.2 = StieltjesFunction.mk _ Ph.1 Ph.2 + SD := by
    ext t
    show zeroExt _ t = zeroExt _ t + (if 0 ≤ t then uD t else 0)
    rw [ehz, e0z]
    dsimp only
    split_ifs
    · simp only [huD, huh, hu0, sub_zero]; ring
    · simp
  unfold stieltjesLIntegral
  rw [dif_pos Ph, dif_pos P0, hsum, StieltjesFunction.measure_add]
  calc ∫⁻ t in Ici 0, f₁ t ∂(StieltjesFunction.mk _ Ph.1 Ph.2).measure
      ≤ ∫⁻ t in Ici 0, f₂ t ∂(StieltjesFunction.mk _ Ph.1 Ph.2).measure :=
        setLIntegral_mono' measurableSet_Ici (fun s hs => hf s hs)
    _ ≤ ∫⁻ t in Ici 0, f₂ t ∂((StieltjesFunction.mk _ Ph.1 Ph.2).measure + SD.measure) :=
        lintegral_mono' (Measure.restrict_mono subset_rfl
          (Measure.le_add_right le_rfl)) (fun _ => le_rfl)

theorem expectG_le {d : ℕ} (M : Params d) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    expectG M ρ Pr B r h ≤ expectG M ρ Pr B 0 0 := by
  unfold expectG
  apply lintegral_mono
  intro ω
  set gG : ℝ → ℝ := fun u => M.muB * u + M.sigmaB * bm B 0 u ω with hgG
  have hgc : Continuous gG :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  have hpath : ∀ a : ℝ, (fun t => regG M B a t ω) =
      fun t => RankBasedSDI.LoadBalancing.skorokhodReg (fun s => a - gG s) t := by
    intro a; funext t; unfold regG; congr 1; funext u; simp only [hgG]; ring
  dsimp only
  rw [hpath h, hpath 0]
  apply stieltjes_le hgc hh
  intro s hs
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [procR_mono' M ρ hc ω hr hs]

theorem bm_sq_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (t : ℝ≥0) :
    ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = (t : ℝ≥0∞) := by
  have hL := hX.toIsPreBrownianReal.hasLaw_eval t
  have h1 : ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = ∫⁻ x, ‖x‖ₑ ^ 2 ∂(gaussianReal 0 t) :=
    hL.lintegral_comp (f := fun x : ℝ => ‖x‖ₑ ^ 2) (by fun_prop)
  rw [h1]
  have hv : variance id (gaussianReal 0 t) = t := variance_id_gaussianReal
  have hm : ∫ x, id x ∂(gaussianReal 0 t) = 0 := integral_id_gaussianReal
  have hev : evariance id (gaussianReal 0 t) = ∫⁻ x, ‖x‖ₑ ^ 2 ∂(gaussianReal 0 t) := by
    unfold evariance; rw [hm]; simp
  rw [← hev]
  have hfin := evariance_lt_top (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  unfold variance at hv
  rw [← ENNReal.ofReal_toReal hfin.ne, hv, ENNReal.ofReal_coe_nnreal]

theorem pos_part_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (max (X t ω) 0) ∂P ≤ 1 + (t : ℝ≥0∞) := by
  calc ∫⁻ ω, ENNReal.ofReal (max (X t ω) 0) ∂P ≤ ∫⁻ ω, 1 + ‖X t ω‖ₑ ^ 2 ∂P := by
        apply lintegral_mono; intro ω
        show ENNReal.ofReal (max (X t ω) 0) ≤ 1 + ‖X t ω‖ₑ ^ 2
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total (X t ω) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]; nlinarith
    _ = 1 + (t : ℝ≥0∞) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          bm_sq_moment hX t]


theorem discretize {A : ℝ → ℝ} {ρ : ℝ} {f : ℝ → ℝ≥0∞}
    (hA : Monotone (zeroExt A) ∧ ∀ x, ContinuousWithinAt (zeroExt A) (Ici x) x)
    (hf : ∀ s, 0 ≤ s → f s ≤ ENNReal.ofReal (Real.exp (-ρ * s))) (hρ : 0 ≤ ρ) :
    stieltjesLIntegral A f ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) * ENNReal.ofReal (A (n + 1)) := by
  unfold stieltjesLIntegral
  rw [dif_pos hA]
  set μ := (StieltjesFunction.mk (zeroExt A) hA.1 hA.2).measure
  calc ∫⁻ t in Ici 0, f t ∂μ ≤ ∫⁻ t in ⋃ n : ℕ, Ico (n : ℝ) (n + 1), f t ∂μ := by
        apply lintegral_mono_set
        intro s hs
        exact mem_iUnion.mpr ⟨⌊s⌋₊, Nat.floor_le hs, Nat.lt_floor_add_one s⟩
    _ ≤ ∑' n : ℕ, ∫⁻ t in Ico (n : ℝ) (n + 1), f t ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) * ENNReal.ofReal (A (n + 1)) := by
        apply ENNReal.tsum_le_tsum; intro n
        calc ∫⁻ t in Ico (n : ℝ) (n + 1), f t ∂μ
            ≤ ∫⁻ t in Ico (n : ℝ) (n + 1), ENNReal.ofReal (Real.exp (-ρ * n)) ∂μ := by
              apply setLIntegral_mono' measurableSet_Ico
              intro s hs
              refine (hf s ((Nat.cast_nonneg n).trans hs.1)).trans ?_
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              nlinarith [hs.1]
          _ = ENNReal.ofReal (Real.exp (-ρ * n)) * μ (Ico (n : ℝ) (n + 1)) :=
              setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (Real.exp (-ρ * n)) * ENNReal.ofReal (A (n + 1)) := by
              gcongr
              calc μ (Ico (n : ℝ) (n + 1)) ≤ μ (Ioc (-1) ((n : ℝ) + 1)) := by
                    apply measure_mono; intro s hs
                    exact ⟨by linarith [hs.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], hs.2.le⟩
                _ = ENNReal.ofReal (A (n + 1)) := by
                    rw [StieltjesFunction.measure_Ioc]
                    show ENNReal.ofReal (zeroExt A ((n:ℝ) + 1) - zeroExt A (-1)) = _
                    unfold zeroExt
                    rw [if_pos (by positivity), if_neg (by norm_num), sub_zero]

/-- the running maximum of `B⁰` (positive part), as a Skorokhod regulator -/
noncomputable def Vsup {Ω : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ω : Ω) : ℝ :=
  RankBasedSDI.LoadBalancing.skorokhodReg (fun s => 0 - bm B 0 s ω) t

theorem Vsup_eq {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    Vsup B t ω = max (runMax (fun u => bm B 0 u ω) t - 0) 0 := by
  rw [← reg_eq (bm_cont hc 0 ω) 0 t ht]; rfl

theorem Vsup_meas {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ) :
    Measurable (fun ω => Vsup B t ω) := by
  set aG : ℝ → ℝ → ℝ := fun _ x => 0 - x with haG
  have e : (fun ω => Vsup B t ω) =
      (fun w => regPath aG w t) ∘ (fun ω (u : ℝ≥0) => B u ω 0) := by
    funext ω
    simp only [Function.comp, Vsup, bm]
    exact skorokhodReg_eq aG (fun u => B u ω 0) t (Continuous.continuousOn (by
      simp only [haG]; exact continuous_const.sub (bm_cont hc 0 ω)))
  rw [e]
  exact (regPath_measurable aG (fun s => by simp only [haG]; fun_prop) t).comp (path_meas hm 0)

theorem regG_le_Vsup {d : ℕ} (M : Params d) (hσ : 0 ≤ M.sigmaB) {Ω : Type*}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    regG M B 0 t ω ≤ |M.muB| * t + M.sigmaB * Vsup B t ω := by
  have hbc : Continuous (fun u => bm B 0 u ω) := bm_cont hc 0 ω
  have hgc : Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul hbc)
  have e1 : regG M B 0 t ω = max (runMax (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) t - 0) 0 := by
    rw [← reg_eq hgc 0 t ht]; unfold regG; congr 1; funext u; ring
  rw [e1, Vsup_eq hc ω ht, sub_zero, sub_zero]
  have hle : runMax (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) t ≤
      |M.muB| * t + M.sigmaB * runMax (fun u => bm B 0 u ω) t := by
    unfold runMax
    rw [max_eq_left ht]
    apply csSup_le ((nonempty_Icc.mpr ht).image _)
    rintro _ ⟨u, hu, rfl⟩
    have h1 : bm B 0 u ω ≤ sSup ((fun u => bm B 0 u ω) '' Icc 0 t) :=
      le_csSup (isCompact_Icc.image hbc).bddAbove (mem_image_of_mem (fun u => bm B 0 u ω) hu)
    have h2 : M.muB * u ≤ |M.muB| * t :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hu.1).trans
        (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h1 hσ
    dsimp only
    linarith
  have h4 : M.sigmaB * runMax (fun u => bm B 0 u ω) t ≤
      M.sigmaB * max (runMax (fun u => bm B 0 u ω) t) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hσ
  have h5 : 0 ≤ |M.muB| * t + M.sigmaB * max (runMax (fun u => bm B 0 u ω) t) 0 := by positivity
  exact max_le (by linarith) h5

theorem sup_set_iff {Ω : Type*} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc0 : 0 < c) :
    c ≤ Vsup B t ω ↔ (c : EReal) ≤ ⨆ s ≤ t.toNNReal, ((fun s ω => B s ω 0) s ω).toEReal := by
  have hbc : Continuous (fun u => bm B 0 u ω) := bm_cont hc 0 ω
  rw [Vsup_eq hc ω ht, sub_zero]
  have hcomp : IsCompact ((fun u => bm B 0 u ω) '' Icc 0 t) := isCompact_Icc.image hbc
  have hne : ((fun u => bm B 0 u ω) '' Icc 0 t).Nonempty := (nonempty_Icc.mpr ht).image _
  have hR : runMax (fun u => bm B 0 u ω) t = sSup ((fun u => bm B 0 u ω) '' Icc 0 t) := by
    unfold runMax; rw [max_eq_left ht]
  constructor
  · intro h
    have h' : c ≤ runMax (fun u => bm B 0 u ω) t := by
      rcases le_max_iff.mp h with h | h
      · exact h
      · linarith
    obtain ⟨u, hu, hmax⟩ := hcomp.sSup_mem hne
    rw [hR, ← hmax] at h'
    have hs : u.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hu.2
    refine le_trans ?_ (le_iSup₂_of_le u.toNNReal hs le_rfl)
    exact EReal.coe_le_coe_iff.mpr h'
  · intro h
    apply le_max_of_le_left
    have : (⨆ s ≤ t.toNNReal, ((fun s ω => B s ω 0) s ω).toEReal) ≤
        ((runMax (fun u => bm B 0 u ω) t : ℝ) : EReal) := by
      apply iSup₂_le
      intro s hs
      apply EReal.coe_le_coe_iff.mpr
      rw [hR]
      have hs' : (s : ℝ) ∈ Icc 0 t := ⟨s.2, (Real.le_toNNReal_iff_coe_le ht).mp hs⟩
      have := le_csSup hcomp.bddAbove (mem_image_of_mem (fun u => bm B 0 u ω) hs')
      simpa [bm] using this
    exact EReal.coe_le_coe_iff.mp (h.trans this)

theorem E_Vsup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian P B)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (Vsup B t ω) ∂P ≤ 2 * (1 + ENNReal.ofReal t) := by
  obtain ⟨hm, hc, hbr, -⟩ := hB
  have hX : IsBrownianReal (fun s ω => B s ω 0) P := hbr 0
  have hXm : Measurable (fun ω => B t.toNNReal ω 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable.comp (hm _)
  have hV0 : ∀ ω, 0 ≤ Vsup B t ω := fun ω => by
    rw [Vsup_eq hc ω ht.le]; exact le_max_right _ _
  rw [lintegral_eq_lintegral_meas_le P (Eventually.of_forall hV0)
    (Vsup_meas hm hc t).aemeasurable]
  have hpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have step : ∀ c ∈ Ioi (0:ℝ), P {ω | c ≤ Vsup B t ω} =
      2 * P {ω | c ≤ max (B t.toNNReal ω 0) 0} := by
    intro c hc0
    have hset : {ω | c ≤ Vsup B t ω} =
        {ω | (c : EReal) ≤ ⨆ s ≤ t.toNNReal, ((fun s ω => B s ω 0) s ω).toEReal} := by
      ext ω; exact sup_set_iff hc ω ht.le hc0
    have hset2 : {ω | c ≤ max (B t.toNNReal ω 0) 0} = {ω | c ≤ (fun s ω => B s ω 0) t.toNNReal ω} := by
      ext ω; simp only [mem_setOf_eq, le_max_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h (not_le.mpr hc0)
      · exact Or.inl
    have hrefl := ProbabilityTheory.IsBrownianReal.reflection hX hpos (le_of_lt hc0)
    rw [hset, hset2]
    rw [measureReal_def, measureReal_def] at hrefl
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hrefl, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_ofNat]
  rw [setLIntegral_congr_fun measurableSet_Ioi step, lintegral_const_mul' _ _ (by norm_num)]
  have hlc := lintegral_eq_lintegral_meas_le (f := fun ω => max (B t.toNNReal ω 0) 0) P
    (Eventually.of_forall (fun ω => le_max_right _ _)) (hXm.max measurable_const).aemeasurable
  rw [← hlc]
  gcongr
  have := pos_part_moment hX t.toNNReal
  simpa [ENNReal.ofReal] using this

theorem E_regG_le {d : ℕ} (M : Params d) (hσ : 0 ≤ M.sigmaB) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian P B)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (regG M B 0 t ω) ∂P ≤
      ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * (2 * (1 + ENNReal.ofReal t)) := by
  have hm := hB.1
  have hc := hB.2.1
  calc ∫⁻ ω, ENNReal.ofReal (regG M B 0 t ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * ENNReal.ofReal (Vsup B t ω) ∂P := by
        apply lintegral_mono; intro ω
        show ENNReal.ofReal (regG M B 0 t ω) ≤
          ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * ENNReal.ofReal (Vsup B t ω)
        have hV0 : 0 ≤ Vsup B t ω := by rw [Vsup_eq hc ω ht.le]; exact le_max_right _ _
        rw [← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (regG_le_Vsup M hσ hc ω ht.le)
    _ = ENNReal.ofReal (|M.muB| * t) + ENNReal.ofReal M.sigmaB * ∫⁻ ω, ENNReal.ofReal (Vsup B t ω) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (Vsup_meas hm hc t).ennreal_ofReal]
    _ ≤ _ := by gcongr; exact E_Vsup_le hB ht

theorem expectG_zero_finite {d : ℕ} (M : Params d) (hM : M.Standing) {ρ : ℝ} (hρ : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : EthierKurtz.IsStandardBrownian Pr B) :
    expectG M ρ Pr B 0 0 < ∞ := by
  have hσ : 0 ≤ M.sigmaB := hM.2.2.2.2.1
  have hm := hB.1
  have hc := hB.2.1
  have hgc : ∀ ω, Continuous (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) := fun ω =>
    (continuous_const.mul continuous_id).add (continuous_const.mul (bm_cont hc 0 ω))
  have hpath : ∀ ω, (fun t => regG M B 0 t ω) = fun t => RankBasedSDI.LoadBalancing.skorokhodReg
      (fun s => 0 - (fun u => M.muB * u + M.sigmaB * bm B 0 u ω) s) t := by
    intro ω; funext t; unfold regG; congr 1; funext u; ring
  set a : ℕ → ℝ := fun n => Real.exp (-ρ * n) *
    (|M.muB| * (n + 1) + M.sigmaB * (2 * (1 + (n + 1)))) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by simp only [ha]; positivity
  have hsum : Summable a := by
    set K : ℝ := |M.muB| + 4 * M.sigmaB
    have hs : Summable (fun n : ℕ => K * ((n : ℝ) ^ 1 * Real.exp (-ρ * n) +
        (n : ℝ) ^ 0 * Real.exp (-ρ * n))) :=
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 hρ).add
        (Real.summable_pow_mul_exp_neg_nat_mul 0 hρ)).mul_left K
    refine hs.of_nonneg_of_le ha0 (fun n => ?_)
    simp only [ha, pow_one, pow_zero, one_mul]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he : 0 < Real.exp (-ρ * n) := Real.exp_pos _
    have hK : |M.muB| * (n + 1) + M.sigmaB * (2 * (1 + (n + 1))) ≤ K * (n + 1) := by
      simp only [K]; nlinarith [abs_nonneg M.muB]
    nlinarith
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
      (ENNReal.ofReal (|M.muB| * ((n:ℝ) + 1)) + ENNReal.ofReal M.sigmaB *
        (2 * (1 + ENNReal.ofReal ((n:ℝ) + 1)))) = ENNReal.ofReal (a n) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    symm
    simp only [ha]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (p := |M.muB| * ((n:ℝ) + 1)) (q := M.sigmaB * (2 * (1 + ((n:ℝ) + 1))))
        (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := M.sigmaB) hσ, ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num),
      ENNReal.ofReal_add (p := (1:ℝ)) (q := (n:ℝ) + 1) zero_le_one (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc expectG M ρ Pr B 0 0
      ≤ ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          ENNReal.ofReal (regG M B 0 (n + 1) ω) ∂Pr := by
        unfold expectG
        apply lintegral_mono; intro ω
        dsimp only
        have hok := stieltjes_ok (hgc ω) 0
        rw [← hpath ω] at hok
        exact discretize hok (fun s hs => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by linarith [procR_nonneg M ρ hc ω 0 hs]))) hρ.le
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          ∫⁻ ω, ENNReal.ofReal (regG M B 0 (n + 1) ω) ∂Pr := by
        rw [lintegral_tsum (fun n => (((regG_meas M hm hc 0 _).ennreal_ofReal).const_mul _).aemeasurable)]
        congr 1; funext n
        rw [lintegral_const_mul _ (regG_meas M hm hc 0 _).ennreal_ofReal]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ρ * n)) *
          (ENNReal.ofReal (|M.muB| * ((n:ℝ) + 1)) + ENNReal.ofReal M.sigmaB *
            (2 * (1 + ENNReal.ofReal ((n:ℝ) + 1)))) := by
        apply ENNReal.tsum_le_tsum; intro n
        gcongr
        exact E_regG_le M hσ hB (by positivity)
    _ = ∑' n : ℕ, ENNReal.ofReal (a n) := by congr 1; funext n; exact hterm n
    _ = ENNReal.ofReal (∑' n, a n) := (ENNReal.ofReal_tsum_of_nonneg ha0 hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

end BenchmarkTracking.Verification.LFin

open BenchmarkTracking.Verification BenchmarkTracking.Verification.LFin

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    (∀ r h : ℝ, 0 ≤ r → 0 ≤ h → expectG M ρ Pr B r h < ∞) ∧
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => phiRep M ρ Pr B q.1 q.2) (Ici 0 ×ˢ Ici 0) :=
  ⟨fun r h hr hh => (expectG_le M ρ Pr hB.2.1 hr hh).trans_lt
      (expectG_zero_finite M hM hρ0 Pr hB),
    phi_C2 M hM ρ hρ0 hσB Pr B hB⟩
