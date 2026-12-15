-- Prove2me | solution 2 for MindUploadingTheory.memory_kernel_perturbation_bound
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T00:47:42.300828+00:00
-- url     : https://prove2.me/submissions/771b768b-122e-4191-9e39-6c0ab245dc58

import Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
open scoped BigOperators
open MindUploadingTheory MeasureTheory

namespace MindUploadingTheory

lemma mem_eq_comp (K u : ℝ → ℝ) (s : ℝ) :
    memoryConvolution K u s = ∫ x in (0:ℝ)..s, K x * u (s - x) := by
  unfold memoryConvolution
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := s) (fun x => K x * u (s - x)) s
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  exact h

lemma mem_cont (K u : ℝ → ℝ) (hK : Continuous K) (hu : Continuous u) :
    Continuous (fun s => memoryConvolution K u s) := by
  have h : (fun s => memoryConvolution K u s) = fun s => ∫ x in (0:ℝ)..s, K x * u (s - x) := by
    funext s; exact mem_eq_comp K u s
  rw [h]
  have hf : Continuous (fun p : ℝ × ℝ => K p.2 * u (p.1 - p.2)) :=
    (hK.comp continuous_snd).mul (hu.comp (continuous_fst.sub continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := MeasureTheory.volume)
    (f := fun s x => K x * u (s - x)) (a₀ := 0) hf continuous_id

lemma tri_bound (k g : ℝ → ℝ) (hk : Continuous k) (hg : Continuous g)
    (hk0 : ∀ x, 0 ≤ k x) (hg0 : ∀ x, 0 ≤ g x) (t B : ℝ) (ht : 0 ≤ t)
    (hB : ∫ x in (0:ℝ)..t, k x ≤ B) :
    ∫ s in (0:ℝ)..t, memoryConvolution k g s ≤ B * ∫ v in (0:ℝ)..t, g v := by
  set h : ℝ → ℝ → ℝ := fun s v => k (s - v) * g v with hh
  set f : ℝ → ℝ → ℝ := fun s v => if v ≤ s then h s v else 0 with hf
  have hhc : Continuous (Function.uncurry h) :=
    (hk.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd)
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 : IntegrableOn (Function.uncurry h) (Set.Icc 0 t ×ˢ Set.Icc 0 t) volume :=
      hhc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 : IntegrableOn (Function.uncurry h) (Set.Ioc 0 t ×ˢ Set.Ioc 0 t) volume :=
      h1.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have h3 : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry h))
        (volume.restrict (Set.Ioc 0 t ×ˢ Set.Ioc 0 t)) :=
      Integrable.indicator h2 (measurableSet_le measurable_snd measurable_fst)
    have hfe : Function.uncurry f = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry h) := by
      funext p
      simp [Set.indicator, hf, Function.uncurry]
    rw [hfe]; exact h3
  have hswap := integral_integral_swap hint
  have e1 : ∀ s ∈ Set.Ioc 0 t, memoryConvolution k g s = ∫ v in Set.Ioc 0 t, f s v := by
    intro s hs
    unfold memoryConvolution
    rw [intervalIntegral.integral_of_le hs.1.le]
    have : ∫ v in Set.Ioc 0 t, f s v = ∫ v in Set.Ioc 0 t, (Set.Iic s).indicator (fun v => h s v) v := by
      apply integral_congr_ae; filter_upwards with v
      simp [hf, Set.indicator]
    rw [this, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hs.2⟩
    rw [hset]
  have e2 : ∫ s in (0:ℝ)..t, memoryConvolution k g s = ∫ s in Set.Ioc 0 t, ∫ v in Set.Ioc 0 t, f s v := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc e1
  have kint : IntervalIntegrable k volume 0 t := hk.intervalIntegrable _ _
  have e3 : ∀ y ∈ Set.Ioc 0 t, ∫ x in Set.Ioc 0 t, f x y = g y * ∫ x in (0:ℝ)..(t - y), k x := by
    intro y hy
    have : ∫ x in Set.Ioc 0 t, f x y = ∫ x in Set.Ioc 0 t, (Set.Ici y).indicator (fun x => k (x - y) * g y) x := by
      apply integral_congr_ae; filter_upwards with x
      simp [hf, hh, Set.indicator]
    rw [this, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hset : Set.Ici y ∩ Set.Ioc 0 t = Set.Icc y t := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hy.1.trans_le h1, h2⟩
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right (fun x => k x) y]
    simp [mul_comm]
  have hcont : Continuous (fun y => g y * ∫ x in (0:ℝ)..(t - y), k x) :=
    hg.mul ((intervalIntegral.continuous_primitive (fun a b => hk.intervalIntegrable a b) 0).comp (continuous_const.sub continuous_id))
  have e4 : ∫ y in Set.Ioc 0 t, ∫ x in Set.Ioc 0 t, f x y = ∫ y in Set.Ioc 0 t, g y * ∫ x in (0:ℝ)..(t - y), k x :=
    setIntegral_congr_fun measurableSet_Ioc e3
  have hgi : IntegrableOn g (Set.Ioc 0 t) := (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hci : IntegrableOn (fun y => g y * ∫ x in (0:ℝ)..(t - y), k x) (Set.Ioc 0 t) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [e2, hswap, e4, intervalIntegral.integral_of_le ht, ← integral_const_mul]
  apply setIntegral_mono_on hci (hgi.const_mul B) measurableSet_Ioc
  intro y hy
  have : ∫ x in (0:ℝ)..(t - y), k x ≤ B := by
    refine le_trans ?_ hB
    apply intervalIntegral.integral_mono_interval (le_refl _) (by linarith [hy.2]) (by linarith [hy.1])
    · exact Filter.Eventually.of_forall hk0
    · exact kint
  nlinarith [hg0 y]


lemma gronwall_affine (w : ℝ → ℝ) (e0 c L t : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L) (he0 : 0 ≤ e0)
    (ht : 0 ≤ t) (hw : Continuous w) (hw0 : ∀ s, 0 ≤ s → 0 ≤ w s)
    (hint : ∀ s, 0 ≤ s → s ≤ t → w s ≤ e0 + c * s + L * ∫ u in (0:ℝ)..s, w u) :
    w t ≤ (e0 + c * t) * Real.exp (L * t) := by
  set A := e0 + c * t with hA
  have hA0 : 0 ≤ A := by positivity
  set u : ℝ → ℝ := fun s => ∫ x in (0:ℝ)..s, w x with hu
  have hud : ∀ s, HasDerivAt u (w s) s := fun s => (hw.integral_hasStrictDerivAt 0 s).hasDerivAt
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s => (hud s).continuousAt
  have hu0 : ∀ s, 0 ≤ s → 0 ≤ u s := fun s hs =>
    intervalIntegral.integral_nonneg hs (fun x hx => hw0 x hx.1)
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := w) (δ := 0) (K := L) (ε := A)
    (a := 0) (b := t) huc.continuousOn (fun x _ => (hud x).hasDerivWithinAt) (by simp [hu])
    (by
      intro x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 x hx.1), abs_of_nonneg (hu0 x hx.1)]
      have := hint x hx.1 hx.2.le
      have h2 : c * x ≤ c * t := mul_le_mul_of_nonneg_left hx.2.le hc
      simp only [hu] at *
      linarith) t ⟨ht, le_refl _⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hu0 t ht), sub_zero] at key
  have h1 := hint t ht (le_refl _)
  have h2 : c * t = c * t := rfl
  by_cases hL0 : L = 0
  · subst hL0
    simp [gronwallBound_K0] at key
    simp
    simp only [hu] at *
    nlinarith
  · rw [gronwallBound_of_K_ne_0 hL0] at key
    have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have : L * u t ≤ A * (Real.exp (L * t) - 1) := by
      have := mul_le_mul_of_nonneg_left key hL
      calc L * u t ≤ L * (0 * Real.exp (L * t) + A / L * (Real.exp (L * t) - 1)) := this
        _ = A * (Real.exp (L * t) - 1) := by field_simp; ring
    simp only [hu] at this h1
    nlinarith [this, h1]

lemma mem_abs_le (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (s : ℝ) (hs : 0 ≤ s) :
    |memoryConvolution a b s| ≤ memoryConvolution (fun x => |a x|) (fun x => |b x|) s := by
  unfold memoryConvolution
  have : Continuous (fun v => a (s - v) * b v) := (ha.comp (continuous_const.sub continuous_id)).mul hb
  refine (intervalIntegral.abs_integral_le_integral_abs hs).trans (le_of_eq ?_)
  congr 1; funext v; simp [abs_mul]

lemma mem_mono (a b b' : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hb' : Continuous b')
    (ha0 : ∀ x, 0 ≤ a x) (s : ℝ) (hs : 0 ≤ s) (hbb : ∀ v ∈ Set.Icc 0 s, b v ≤ b' v) :
    memoryConvolution a b s ≤ memoryConvolution a b' s := by
  unfold memoryConvolution
  apply intervalIntegral.integral_mono_on hs
  · exact ((ha.comp (continuous_const.sub continuous_id)).mul hb).intervalIntegrable _ _
  · exact ((ha.comp (continuous_const.sub continuous_id)).mul hb').intervalIntegrable _ _
  · intro v hv
    exact mul_le_mul_of_nonneg_left (hbb v hv) (ha0 _)

lemma mem_const_mul (a b : ℝ → ℝ) (c s : ℝ) :
    memoryConvolution a (fun v => c * b v) s = c * memoryConvolution a b s := by
  unfold memoryConvolution
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext v; ring

lemma mem_const (a : ℝ → ℝ) (M s : ℝ) :
    memoryConvolution a (fun _ => M) s = M * ∫ x in (0:ℝ)..s, a x := by
  unfold memoryConvolution
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := s) (fun x => a x) s
  simp only [sub_self, sub_zero] at h
  rw [intervalIntegral.integral_mul_const, h, mul_comm]

lemma mem_split (K Kh u uh : ℝ → ℝ) (hK : Continuous K) (hKh : Continuous Kh)
    (hu : Continuous u) (huh : Continuous uh) (s : ℝ) :
    memoryConvolution K u s - memoryConvolution Kh uh s
      = memoryConvolution K (fun v => u v - uh v) s
        + memoryConvolution (fun x => K x - Kh x) uh s := by
  unfold memoryConvolution
  have c1 : Continuous (fun v => K (s - v) * (u v - uh v)) :=
    (hK.comp (continuous_const.sub continuous_id)).mul (hu.sub huh)
  have c2 : Continuous (fun v => (K (s - v) - Kh (s - v)) * uh v) :=
    ((hK.comp (continuous_const.sub continuous_id)).sub (hKh.comp (continuous_const.sub continuous_id))).mul huh
  have c3 : Continuous (fun v => K (s - v) * u v) := (hK.comp (continuous_const.sub continuous_id)).mul hu
  have c4 : Continuous (fun v => Kh (s - v) * uh v) := (hKh.comp (continuous_const.sub continuous_id)).mul huh
  rw [← intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  congr 1; funext v; ring

end MindUploadingTheory

theorem solution
    (F G K Kh eta etah z zh : ℝ → ℝ)
    (T LF LG B M delta r e0 : ℝ)
    (hT : 0 ≤ T) (hLF : 0 ≤ LF) (hLG : 0 ≤ LG) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hd : 0 ≤ delta) (hr : 0 ≤ r) (he0 : 0 ≤ e0)
    (hF : Continuous F) (hG : Continuous G)
    (hK : Continuous K) (hKh : Continuous Kh)
    (heta : Continuous eta) (hetah : Continuous etah)
    (hz : Continuous z) (hzh : Continuous zh)
    (hFl : ∀ x y, |F x - F y| ≤ LF * |x-y|)
    (hGl : ∀ x y, |G x - G y| ≤ LG * |x-y|)
    (hKb : ∫ s in (0:ℝ)..T, |K s| ≤ B)
    (hKd : ∫ s in (0:ℝ)..T, |K s - Kh s| ≤ delta)
    (hGb : ∀ t ∈ Set.Icc 0 T, |G (zh t)| ≤ M)
    (her : ∀ t ∈ Set.Icc 0 T, |eta t - etah t| ≤ r)
    (hinit : |z 0 - zh 0| ≤ e0)
    (hzEq : ∀ t ∈ Set.Icc 0 T,
      z t = z 0 + ∫ s in (0:ℝ)..t,
        (F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s))
    (hzhEq : ∀ t ∈ Set.Icc 0 T,
      zh t = zh 0 + ∫ s in (0:ℝ)..t,
        (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s)) :
    ∀ t ∈ Set.Icc 0 T,
      |z t - zh t| ≤ (e0 + (M*delta+r)*t) * Real.exp ((LF+LG*B)*t) := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hGz : Continuous (fun v => G (z v)) := hG.comp hz
  have hGzh : Continuous (fun v => G (zh v)) := hG.comp hzh
  set dd : ℝ → ℝ := fun s => |z s - zh s| with hdd
  have hdd_c : Continuous dd := (hz.sub hzh).abs
  have hdd0 : ∀ s, 0 ≤ dd s := fun s => abs_nonneg _
  have hKabs : Continuous (fun x => |K x|) := hK.abs
  have hmK := mem_cont _ _ hKabs hdd_c
  set c := M * delta + r with hc
  have hc0 : 0 ≤ c := by positivity
  have hL0 : 0 ≤ LF + LG * B := by positivity
  have main : ∀ s, 0 ≤ s → s ≤ T → dd s ≤ e0 + c * s + (LF + LG * B) * ∫ u in (0:ℝ)..s, dd u := by
    intro s hs0 hsT
    have hsm : Set.Icc 0 s ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl hsT
    have key : ∀ x ∈ Set.Icc (0:ℝ) s,
        |F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x)|
          ≤ LF * dd x + LG * memoryConvolution (fun x => |K x|) dd x + c := by
      intro x hx
      have hxT : x ≤ T := hx.2.trans hsT
      have hsplit := mem_split K Kh _ _ hK hKh hGz hGzh x
      rw [hsplit]
      have b1 : |F (z x) - F (zh x)| ≤ LF * dd x := by
        have := hFl (z x) (zh x); simpa [hdd] using this
      have b2 : |memoryConvolution K (fun v => G (z v) - G (zh v)) x|
          ≤ LG * memoryConvolution (fun x => |K x|) dd x := by
        refine (mem_abs_le _ _ hK (hGz.sub hGzh) x hx.1).trans ?_
        rw [← mem_const_mul]
        apply mem_mono _ _ _ hKabs (hGz.sub hGzh).abs (continuous_const.mul hdd_c) (fun _ => abs_nonneg _) x hx.1
        intro v _
        exact hGl (z v) (zh v)
      have b3 : |memoryConvolution (fun x => K x - Kh x) (fun v => G (zh v)) x| ≤ M * delta := by
        refine (mem_abs_le _ _ (hK.sub hKh) hGzh x hx.1).trans ?_
        refine (mem_mono _ _ (fun _ => M) (hK.sub hKh).abs hGzh.abs continuous_const (fun _ => abs_nonneg _) x hx.1
          (fun v hv => hGb v ⟨hv.1, hv.2.trans hxT⟩)).trans ?_
        rw [mem_const]
        apply mul_le_mul_of_nonneg_left _ hM
        refine le_trans ?_ hKd
        apply intervalIntegral.integral_mono_interval le_rfl hx.1 hxT
        · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
        · exact ((hK.sub hKh).abs).intervalIntegrable _ _
      have b4 := her x (hsm hx)
      have t1 := abs_add_le (F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v) - G (zh v)) x
          + memoryConvolution (fun x => K x - Kh x) (fun v => G (zh v)) x)) (eta x - etah x)
      have t2 := abs_add_le (F (z x) - F (zh x)) (memoryConvolution K (fun v => G (z v) - G (zh v)) x
          + memoryConvolution (fun x => K x - Kh x) (fun v => G (zh v)) x)
      have t3 := abs_add_le (memoryConvolution K (fun v => G (z v) - G (zh v)) x)
          (memoryConvolution (fun x => K x - Kh x) (fun v => G (zh v)) x)
      linarith
    have cF : Continuous (fun x => F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x)) :=
      ((hF.comp hz).sub (hF.comp hzh)).add ((mem_cont _ _ hK hGz).sub (mem_cont _ _ hKh hGzh)) |>.add (heta.sub hetah)
    have ci1 : Continuous (fun x => F (z x) + memoryConvolution K (fun v => G (z v)) x + eta x) :=
      ((hF.comp hz).add (mem_cont _ _ hK hGz)).add heta
    have ci2 : Continuous (fun x => F (zh x) + memoryConvolution Kh (fun v => G (zh v)) x + etah x) :=
      ((hF.comp hzh).add (mem_cont _ _ hKh hGzh)).add hetah
    have hid : z s - zh s = (z 0 - zh 0) + ∫ x in (0:ℝ)..s,
        (F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x)) := by
      have e1 := hzEq s ⟨hs0, hsT⟩
      have e2 := hzhEq s ⟨hs0, hsT⟩
      have : ∫ x in (0:ℝ)..s, (F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x))
          = (∫ x in (0:ℝ)..s, (F (z x) + memoryConvolution K (fun v => G (z v)) x + eta x))
            - ∫ x in (0:ℝ)..s, (F (zh x) + memoryConvolution Kh (fun v => G (zh v)) x + etah x) := by
        rw [← intervalIntegral.integral_sub (ci1.intervalIntegrable _ _) (ci2.intervalIntegrable _ _)]
        congr 1; funext x; ring
      rw [this]; linarith
    have cB : Continuous (fun x => LF * dd x + LG * memoryConvolution (fun x => |K x|) dd x + c) :=
      ((continuous_const.mul hdd_c).add (continuous_const.mul hmK)).add continuous_const
    have step1 : dd s ≤ e0 + ∫ x in (0:ℝ)..s, (LF * dd x + LG * memoryConvolution (fun x => |K x|) dd x + c) := by
      have h1 : dd s ≤ |z 0 - zh 0| + |∫ x in (0:ℝ)..s,
        (F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x))| := by
        simp only [hdd]; rw [hid]; exact abs_add_le _ _
      have h2 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := 0) (b := s) (f := fun x => (F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x))) hs0
      have h3 : ∫ x in (0:ℝ)..s, |(F (z x) - F (zh x) + (memoryConvolution K (fun v => G (z v)) x
            - memoryConvolution Kh (fun v => G (zh v)) x) + (eta x - etah x))|
          ≤ ∫ x in (0:ℝ)..s, (LF * dd x + LG * memoryConvolution (fun x => |K x|) dd x + c) :=
        intervalIntegral.integral_mono_on hs0 (cF.abs.intervalIntegrable _ _) (cB.intervalIntegrable _ _) key
      linarith
    have hBs : ∫ x in (0:ℝ)..s, |K x| ≤ B := by
      refine le_trans ?_ hKb
      apply intervalIntegral.integral_mono_interval le_rfl hs0 hsT
      · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
      · exact hKabs.intervalIntegrable _ _
    have htri := tri_bound (fun x => |K x|) dd hKabs hdd_c (fun x => abs_nonneg _) hdd0 s B hs0 hBs
    have hsplit : ∫ x in (0:ℝ)..s, (LF * dd x + LG * memoryConvolution (fun x => |K x|) dd x + c)
        = LF * (∫ x in (0:ℝ)..s, dd x) + LG * (∫ x in (0:ℝ)..s, memoryConvolution (fun x => |K x|) dd x) + c * s := by
      have i1 : IntervalIntegrable (fun x => LF * dd x) volume 0 s := (continuous_const.mul hdd_c).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x => LG * memoryConvolution (fun x => |K x|) dd x) volume 0 s :=
        (continuous_const.mul hmK).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun _ : ℝ => c) volume 0 s := continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (f := fun x => LF * dd x + LG * memoryConvolution (fun x => |K x|) dd x)
          (g := fun _ => c) (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    rw [hsplit] at step1
    nlinarith [mul_le_mul_of_nonneg_left htri hLG]
  have := gronwall_affine dd e0 c (LF + LG * B) t hc0 hL0 he0 ht0 hdd_c (fun s _ => hdd0 s)
    (fun s hs0 hst => main s hs0 (hst.trans htT))
  exact this

