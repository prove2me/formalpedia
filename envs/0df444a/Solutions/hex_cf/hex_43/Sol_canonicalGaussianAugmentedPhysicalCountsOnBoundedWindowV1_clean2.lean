-- Prove2me | solution 1 for canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T16:34:01.710935+00:00
-- url     : https://prove2.me/submissions/16df97cd-4f59-4695-a8ab-47547fb48233

--
-- CLEAN RE-PUBLICATION, SECOND GENERATION (campaign round 59, route B6b).
-- First generation card : canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean
-- Original card        : canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1
-- Original proof       : submission 9738cc91-c357-43d6-b498-f7fb6fe383c9 by WillR (2026-12-03T14:42:43.656958+00:00)
-- Same statement, same mathematics.  The only change: this card names its
-- children by their second-generation names, so that the historical
-- decomposition rows of the original cards - the rows that carried the
-- false-as-typed children - are not reproduced.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_f8.hex_59.Thm_Kyprianou_Ch01_iIndepFun_paired_independent_processes
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_d8.hex_ad.Thm_Kyprianou_Ch02_normalisedBrownianDriverExistsV1
import Theorems.hex_37.hex_d6.Thm_Kyprianou_Ch02_gaussianDriftIndependentIncrementsV1
import Theorems.hex_7d.hex_92.Thm_Kyprianou_Ch02_sourceFaithfulGaussianDriftStationaryIncrementsV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Theorems.hex_45.hex_43.Thm_canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean2
import Theorems.hex_a9.hex_7f.Thm_Kyprianou_Ch02_poissonRandomMeasureProductSndV1
import Theorems.hex_00.hex_45.Thm_intrinsicJumpMeasureAddContinuousPathV1
import Theorems.hex_fd.hex_0c.Thm_Kyprianou_Ch02_indepFunSeparateProductCoordinatesV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
set_option linter.style.haveILetI false
open scoped NNReal ENNReal Topology


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem map_map_of_aemeasurable' {α β γ : Type} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {f : α → β}
    {g : β → γ} (hf : AEMeasurable f μ) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs]
  rfl

private theorem isLevyProcess_add_of_indepFun_whole_path
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : NNReal → Ω → ℝ) (hU : IsLevyProcess U P) (hV : IsLevyProcess V P)
    (hUV : IndepFun (fun w t => U t w) (fun w t => V t w) P) :
    IsLevyProcess (fun t w => U t w + V t w) P := by
  have hmU t := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P U hU t
  have hmV t := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P V hV t
  let W (t : NNReal) (w : Ω) := U t w + V t w
  change IsLevyProcess W P
  have hadd (s t : NNReal) (w : Ω) :
      increment W s t w = increment U s t w + increment V s t w := by
    simp only [increment, W]
    ring
  have hi (s t : NNReal) :
      IndepFun (increment U s t) (increment V s t) P := by
    change IndepFun
      ((fun f : NNReal → ℝ => f t - f s) ∘ (fun w t => U t w))
      ((fun f : NNReal → ℝ => f t - f s) ∘ (fun w t => V t w)) P
    exact hUV.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
  have hamU (s t : NNReal) : AEMeasurable (increment U s t) P := (hmU t).sub (hmU s)
  have hamV (s t : NNReal) : AEMeasurable (increment V s t) P := (hmV t).sub (hmV s)
  have hmap (s t : NNReal) : P.map (increment W s t) =
      ((P.map (increment U s t)).prod (P.map (increment V s t))).map (fun p : ℝ × ℝ => p.1 + p.2) := by
    rw [← IndepFun.map_prod_eq_prod_map_map (hamU s t) (hamV s t) (hi s t),
      map_map_of_aemeasurable' ((hamU s t).prodMk (hamV s t))
        (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) from measurable_fst.add measurable_snd)]
    congr 1
    funext w
    exact hadd s t w
  have hamW (s t : NNReal) : AEMeasurable (increment W s t) P := by
    have he : increment W s t = increment U s t + increment V s t := funext (hadd s t)
    rw [he]
    exact (hamU s t).add (hamV s t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext w
    change U 0 w + V 0 w = 0
    rw [hU.start_zero,hV.start_zero]; simp
  · intro n t ht
    have hpair : iIndepFun (fun (i : Fin n) w =>
        (increment U (t i.castSucc) (t i.succ) w,
          increment V (t i.castSucc) (t i.succ) w)) P := by
      apply Kyprianou.Ch01.iIndepFun_paired_independent_processes P _ _
        (hU.indep_increments n t ht) (hV.indep_increments n t ht) _ (fun i => hamU _ _) (fun i => hamV _ _)
      change IndepFun
        ((fun f : NNReal → ℝ => fun i : Fin n => f (t i.succ) - f (t i.castSucc)) ∘ (fun w a => U a w))
        ((fun f : NNReal → ℝ => fun i : Fin n => f (t i.succ) - f (t i.castSucc)) ∘ (fun w a => V a w)) P
      exact hUV.comp (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
        (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
    have he : (fun i : Fin n => increment W (t i.castSucc) (t i.succ)) =
        (fun i => (fun p : ℝ × ℝ => p.1 + p.2) ∘ fun w =>
          (increment U (t i.castSucc) (t i.succ) w,
          increment V (t i.castSucc) (t i.succ) w)) := by
      funext i w
      exact hadd _ _ _
    rw [he]
    exact hpair.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
      (fun _ => measurable_fst.add measurable_snd)
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    · exact hamW s (s+t)
    · exact hamW 0 t
    · rw [hmap, hmap, (hU.stationary_increments s t).map_eq,
        (hV.stationary_increments s t).map_eq]
  · filter_upwards [hU.cadlag_ae, hV.cadlag_ae] with w hu hv
    intro t
    refine ⟨(hu t).1.add (hv t).1, ?_⟩
    obtain ⟨a, ha⟩ := (hu t).2
    obtain ⟨b, hb⟩ := (hv t).2
    exact ⟨a+b, ha.add hb⟩


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem map_measurePreserving_from_ae {Ω Λ E : Type}
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Λ} {f : Ω → Λ}
    (hf : MeasurePreserving f P Q) {g : Λ → E} (hg : AEMeasurable g Q) :
    P.map (g ∘ f) = Q.map g := by
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (hg.comp_quasiMeasurePreserving hf.quasiMeasurePreserving) hA,
    Measure.map_apply_of_aemeasurable hg hA, ← hf.map_eq]
  exact (Measure.map_apply₀ hf.measurable.aemeasurable (hf.map_eq ▸ hg.nullMeasurable hA)).symm

private theorem levyProcess_comp_measurePreserving_ae
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Z : NNReal → Λ → ℝ) (hZ : IsLevyProcess Z Q)
    (f : Ω → Λ) (hf : MeasurePreserving f P Q) :
    IsLevyProcess (fun t w => Z t (f w)) P := by
  have hm (t : NNReal) := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 Q Z hZ t
  have hi (s t : NNReal) : AEMeasurable (increment Z s t) Q := (hm t).sub (hm s)
  have hset (A : Set Λ) (hA : NullMeasurableSet A Q) : P (f ⁻¹' A) = Q A := by
    rw [← hf.map_eq]
    exact (Measure.map_apply₀ hf.measurable.aemeasurable (by rwa [hf.map_eq])).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext w
    change Z 0 (f w) = 0
    rw [hZ.start_zero]
  · intro n t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    let J (i : Fin n) := increment Z (t i.castSucc) (t i.succ) ⁻¹' A i
    have hJ (i : Fin n) (h : i ∈ S) : NullMeasurableSet (J i) Q :=
      (hi _ _).nullMeasurable (hA i h)
    have hJall : NullMeasurableSet (⋂ i ∈ S, J i) Q :=
      NullMeasurableSet.biInter S.countable_toSet hJ
    change P (⋂ i ∈ S, f ⁻¹' J i) = ∏ i ∈ S, P (f ⁻¹' J i)
    simp_rw [← Set.preimage_iInter] 
    rw [hset _ hJall]
    rw [(hZ.indep_increments n t ht).measure_inter_preimage_eq_mul S hA]
    exact Finset.prod_congr rfl fun i h => (hset _ (hJ i h)).symm
  · intro s t
    refine ⟨(hi _ _).comp_quasiMeasurePreserving hf.quasiMeasurePreserving,
      (hi _ _).comp_quasiMeasurePreserving hf.quasiMeasurePreserving, ?_⟩
    rw [show increment (fun t w => Z t (f w)) s (s + t) =
          increment Z s (s + t) ∘ f from rfl,
        show increment (fun t w => Z t (f w)) 0 t = increment Z 0 t ∘ f from rfl,
        map_measurePreserving_from_ae hf (hi _ _), map_measurePreserving_from_ae hf (hi _ _)]
    exact (hZ.stationary_increments s t).map_eq
  · exact ae_of_ae_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hZ.cadlag_ae)


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem brownianScaledLevyAndMarginalChar
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : LevyStochCalc.Brownian.BrownianMotion P) (hB0 : ∀ w, B.W 0 w = 0) (σ : NNReal) :
    let G (t : NNReal) (w : Ω) := (σ : ℝ) * B.W (t : ℝ) w
    IsLevyProcess G P ∧ (∀ t, Measurable (G t)) ∧
      (∀ᵐ w ∂P, Continuous (fun t => G t w)) ∧
      ∀ t (ξ : ℝ), charFun (P.map (G t)) ξ =
        Complex.exp (-(((t : ℝ) : ℂ) * (((σ ^ 2 : NNReal) : ℝ) * ξ ^ 2 / 2 : ℝ))) := by
  dsimp
  let G (t : NNReal) (w : Ω) := (σ : ℝ) * B.W (t : ℝ) w
  have hM (t : NNReal) : Measurable (G t) := measurable_const.mul (B.measurable_eval _)
  have hc : ∀ᵐ w ∂P, Continuous (fun t => G t w) :=
    B.continuous_paths.mono fun w hw => continuous_const.mul (hw.comp NNReal.continuous_coe)
  change IsLevyProcess G P ∧ (∀ t, Measurable (G t)) ∧
      (∀ᵐ w ∂P, Continuous (fun t => G t w)) ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hM, hc, ?_⟩
  · funext w
    simp [G,hB0]
  · simpa [G] using Kyprianou.Ch02.gaussianDriftIndependentIncrementsV1 P 0 σ B hB0
  · simpa [G] using Kyprianou.Ch02.sourceFaithfulGaussianDriftStationaryIncrementsV1 P 0 σ B hB0
  · exact hc.mono fun w hw t =>
      ⟨hw.continuousAt.continuousWithinAt, ⟨_,hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  · intro t ξ
    by_cases ht : t = 0
    · subst t
      change charFun (P.map (G 0)) ξ = _
      have hz : G 0 = fun _ => (0 : ℝ) := by funext w; simp [G,hB0]
      rw [hz]
      simp [Measure.map_const]
    have hpos : 0 < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht
    have hb : P.map (B.W (t : ℝ)) = gaussianReal 0 t := by
      have hh := B.increment_gaussian (s := 0) (t := (t : ℝ)) le_rfl hpos
      simpa only [hB0, sub_zero] using
        (hh.trans (congrArg (gaussianReal 0) (show (⟨(t : ℝ) - 0, by positivity⟩ : NNReal) = t from
          Subtype.ext (sub_zero _))))
    change charFun (P.map ((fun x : ℝ => (σ : ℝ) * x) ∘ B.W ↑t)) ξ = _
    rw [← Measure.map_map
      (show Measurable (fun x : ℝ => (σ : ℝ) * x) from measurable_const.mul measurable_id)
      (B.measurable_eval _),
      charFun_map_mul, hb, charFun_gaussianReal]
    congr 1
    push_cast
    ring


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem charFun_product_independent_add_ae {Ω Λ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (g : Λ → ℝ) (hf : AEMeasurable f P) (hg : AEMeasurable g Q) (ξ : ℝ) :
    charFun ((P.prod Q).map (fun w => f w.1 + g w.2)) ξ =
      charFun (P.map f) ξ * charFun (Q.map g) ξ := by
  have hf' : AEMeasurable (f ∘ Prod.fst : Ω × Λ → ℝ) (P.prod Q) :=
    hf.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
  have hg' : AEMeasurable (g ∘ Prod.snd : Ω × Λ → ℝ) (P.prod Q) :=
    hg.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving
  have hsum : AEMeasurable (fun w : Ω × Λ => f w.1 + g w.2) (P.prod Q) := hf'.add hg'
  let F (x : ℝ) := Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)
  have hF : Measurable F := by fun_prop
  simp_rw [charFun_apply_real]
  rw [integral_map hsum hF.aestronglyMeasurable, integral_map hf hF.aestronglyMeasurable,
    integral_map hg hF.aestronglyMeasurable]
  calc
    _ = ∫ w : Ω × Λ, F (f w.1) * F (g w.2) ∂P.prod Q := by
      apply integral_congr_ae
      filter_upwards with w
      dsimp [F]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := integral_prod_mul (μ := P) (ν := Q) (F ∘ f) (F ∘ g)

theorem solution
    (b : ℝ) (σ : NNReal) (ν : Measure ℝ) (hν : IsLevyMeasure ν) [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,σ^2,ν,hν⟩ ξ)) ∧
          ∀ᵐ w ∂P, ∀ B : Set ℝ, MeasurableSet B →
            (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
            ∀ C : Set (ℝ × ℝ), MeasurableSet C →
              C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
              pathJumpMeasure Z (fun t v => Function.leftLim (fun u => Z u v) t) w C = N.N w C := by
  obtain ⟨ΩB,mB,PB,hPB,B,hB0⟩ := Kyprianou.Ch02.normalisedBrownianDriverExistsV1
  letI : MeasurableSpace ΩB := mB
  letI : IsProbabilityMeasure PB := hPB
  obtain ⟨ΩJ,mJ,PJ,hPJ,NJ,J,hJ,hJchar,hJcount⟩ :=
    canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean2 b ν hν T
  letI : MeasurableSpace ΩJ := mJ
  letI : IsProbabilityMeasure PJ := hPJ
  let P := PB.prod PJ
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (PB.prod PJ))
  let G (t : NNReal) (w : ΩB) := (σ : ℝ) * B.W (t : ℝ) w
  have hbg := brownianScaledLevyAndMarginalChar PB B hB0 σ
  change IsLevyProcess G PB ∧ (∀ t, Measurable (G t)) ∧
      (∀ᵐ w ∂PB, Continuous (fun t => G t w)) ∧ _ at hbg
  obtain ⟨hG,hGm,hGc,hGchar⟩ := hbg
  have hFst : MeasurePreserving Prod.fst P PB := measurePreserving_fst
  have hSnd : MeasurePreserving Prod.snd P PJ := measurePreserving_snd
  let W (t : NNReal) (w : ΩB × ΩJ) := G t w.1 + J t w.2
  obtain ⟨N,hN⟩ := Kyprianou.Ch02.poissonRandomMeasureProductSndV1 PB PJ ν NJ
  refine ⟨ΩB × ΩJ, inferInstance, P, inferInstance, N, W, ?_, ?_, ?_⟩
  · exact isLevyProcess_add_of_indepFun_whole_path P
      (fun t (w : ΩB × ΩJ) => G t w.1) (fun t (w : ΩB × ΩJ) => J t w.2)
      (levyProcess_comp_measurePreserving_ae P PB G hG Prod.fst hFst)
      (levyProcess_comp_measurePreserving_ae P PJ J hJ Prod.snd hSnd)
      (Kyprianou.Ch02.indepFunSeparateProductCoordinatesV1 PB PJ (fun w t => G t w) (fun w t => J t w))
  · intro t ξ
    change charFun ((PB.prod PJ).map (fun w : ΩB × ΩJ => G t w.1 + J t w.2)) ξ = _
    rw [charFun_product_independent_add_ae PB PJ (G t) (J t) (hGm t).aemeasurable
        (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 PJ J hJ t) ξ,
      hGchar t ξ, hJchar t ξ, ← Complex.exp_add]
    congr 1
    simp only [Kyprianou.Ch01.levyTripleExponent]
    push_cast
    ring
  · have hc : ∀ᵐ w : ΩB × ΩJ ∂P, Continuous (fun t => G t w.1) :=
      ae_of_ae_map hFst.measurable.aemeasurable (by rw [hFst.map_eq]; exact hGc)
    have hj : ∀ᵐ w : ΩB × ΩJ ∂P, ProbabilityTheory.IsCadlag (fun t => J t w.2) :=
      ae_of_ae_map hSnd.measurable.aemeasurable (by rw [hSnd.map_eq]; exact hJ.cadlag_ae)
    have hk : ∀ᵐ w : ΩB × ΩJ ∂P, ∀ B : Set ℝ, MeasurableSet B →
        (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
        ∀ C : Set (ℝ × ℝ), MeasurableSet C →
          C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
          pathJumpMeasure J (fun t v => Function.leftLim (fun u => J u v) t) w.2 C = NJ.N w.2 C :=
      ae_of_ae_map hSnd.measurable.aemeasurable (by rw [hSnd.map_eq]; exact hJcount)
    filter_upwards [hc,hj,hk] with w hwc hwj hw
    intro B hB hsep C hC hsub
    have hz {f : NNReal → ℝ} : Function.leftLim f 0 = f 0 :=
      leftLim_eq_of_isBot (fun _ => zero_le)
    have he := intrinsicJumpMeasureAddContinuousPathV1
      (fun t => J t w.2) (fun t => G t w.1) hwj hwc hz hz
    have hval : pathJumpMeasure W (fun t v => Function.leftLim (fun u => W u v) t) w C =
      pathJumpMeasure J (fun t v => Function.leftLim (fun u => J u v) t) w.2 C := by
      change pathJumpMeasure (fun t (_ : Unit) => W t w)
        (fun t (_ : Unit) => Function.leftLim (fun u => W u w) t) () C =
          pathJumpMeasure (fun t (_ : Unit) => J t w.2)
            (fun t (_ : Unit) => Function.leftLim (fun u => J u w.2) t) () C
      simpa only [W,add_comm] using congrArg (fun μ : Measure (ℝ × ℝ) => μ C) he
    rw [hval, hN w]
    exact hw B hB hsep C hC hsub

