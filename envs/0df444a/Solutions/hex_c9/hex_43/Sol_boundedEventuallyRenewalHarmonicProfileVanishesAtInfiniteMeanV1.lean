-- Prove2me | solution 1 for boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:12:07.302117+00:00
-- url     : https://prove2.me/submissions/3a993e4a-2827-4ba1-a412-98f92c306afc

import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A] (a : ℝ) (ha : 0 < a) (haS : a ∈ A.support)
    (T : ℝ → ENNReal) (hT : Antitone T) (htop : T 0 ≠ ⊤)
    (hInf : (∫⁻ s in Ici (0:ℝ), T s ∂volume) = ⊤)
    (Z : ℝ → ℝ) (hUC : UniformContinuous Z) (hB : ∀ t, 0 ≤ Z t ∧ Z t ≤ 1)
    (hHarm : ∀ᶠ x in atTop, Z x = ∫ y, Z (x-y) ∂A)
    (K : ENNReal) (hK : K ≠ ⊤)
    (hTest : ∀ x, (∫⁻ s in Ici (0:ℝ), T s * ENNReal.ofReal (Z (x-s)) ∂volume) ≤ K) :
    Tendsto Z atTop (𝓝 0) := by
  have maximalRenewalHarmonicValuePropagatesAlongSupportV1
      (A : Measure ℝ) [IsProbabilityMeasure A]
      (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ)
      (hRange : ∀ t, 0 ≤ g t ∧ g t ≤ M)
      (hHarm : ∀ x : ℝ, g x = ∫ y, g (x-y) ∂A)
      (s : ℝ) (hs : s ∈ A.support) (x : ℝ) (hx : g x = M) :
      ∀ n : ℕ, g (x - (n : ℝ)*s) = M := by
    have hStep (u : ℝ) (hu : g u = M) : g (u-s) = M := by
      let h (v : ℝ) := g (u-v)
      have hcont : Continuous h := hg.comp (continuous_const.sub continuous_id)
      have hint : Integrable h A := by
        refine (integrable_const M).mono' hcont.measurable.aestronglyMeasurable ?_
        exact Eventually.of_forall (fun v => by
          rw [Real.norm_eq_abs,abs_of_nonneg ((hRange (u-v)).1)]
          exact (hRange (u-v)).2)
      have hInt : (∫ v, h v ∂A) = ∫ _ : ℝ, M ∂A := by simpa using (hHarm u).symm.trans hu
      have hAe : h =ᵐ[A] (fun _ => M) :=
        (integral_eq_iff_of_ae_le hint (integrable_const M) (Eventually.of_forall (fun v => (hRange (u-v)).2))).mp hInt
      by_contra! hn
      have hlt : h s < M := lt_of_le_of_ne (hRange (u-s)).2 hn
      have hnhood : {v | h v < M} ∈ 𝓝 s := hcont.continuousAt (Iio_mem_nhds hlt)
      have hp := (Measure.mem_support_iff_forall s).1 hs _ hnhood
      have hNull : A {v | h v < M} = 0 := by
        apply measure_mono_null (t := {v | ¬h v = M}) (fun v hv => ne_of_lt hv)
        exact ae_iff.mp hAe
      exact hp.ne' hNull
    intro n
    induction n with
    | zero => simpa using hx
    | succ n hn =>
      have hh := hStep (x-(n:ℝ)*s) hn
      have he : x-((n+1:ℕ):ℝ)*s = (x-(n:ℝ)*s)-s := by
        simp only [Nat.cast_add,Nat.cast_one]
        ring
      rwa [he]
  have periodicPositiveLowerWindowsAgainstInfiniteMonotoneTailDivergeV1
      (T G : ℝ → ENNReal) (hT : Antitone T) (hTop : T 0 ≠ ⊤)
      (hInfinite : (∫⁻ s in Ici (0:ℝ), T s ∂volume) = ⊤)
      (a d b : ℝ) (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) (hb : 0 < b)
      (hWindow : ∀ (n : ℕ) s, s ∈ Ioc ((n:ℝ)*a) ((n:ℝ)*a+d) → ENNReal.ofReal b ≤ G s) :
      (∫⁻ s in Ici (0:ℝ), T s * G s ∂volume) = ⊤ := by
    let f (n : ℕ) := ((n:ℝ)+1)*a
    let I (n : ℕ) := Ioc (f n) (f (n+1))
    let J (n : ℕ) := Ioc ((n:ℝ)*a) ((n:ℝ)*a+d)
    have hf : Monotone f := by
      intro i j hij
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hij) 1) ha.le
    have hNo : ¬BddAbove (Set.range f) := by
      rintro ⟨c,hc⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (c/a)
      have hh : c < (n:ℝ)*a := (div_lt_iff₀ ha).mp hn
      have hf' : (n:ℝ)*a ≤ f n := mul_le_mul_of_nonneg_right (by linarith) ha.le
      exact (hh.trans_le hf').not_ge (hc (Set.mem_range_self n))
    have hI : (⋃ n, I n) = Ioi a := by
      have he := iUnion_Ioc_map_succ_eq_Ioi (f := f) (fun n => hf (Nat.zero_le n)) hNo
      change (⋃ n : ℕ, Ioc (f n) (f (n+1))) = Ioi (f 0) at he
      simpa only [I, f, Nat.cast_zero,zero_add,one_mul] using he
    have hIdis : Pairwise (fun i j => Disjoint (I i) (I j)) :=
      hf.pairwise_disjoint_on_Ioc_succ
    have hT0 : (∫⁻ s in Icc (0:ℝ) a, T s ∂volume) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := T 0 * ENNReal.ofReal a)
        (ENNReal.mul_ne_top hTop ENNReal.ofReal_ne_top) ?_
      calc
        _ ≤ ∫⁻ _ in Icc (0:ℝ) a, T 0 ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with s hs
          exact hT hs.1
        _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    have hTail : (∫⁻ s in Ioi a, T s ∂volume) = ⊤ := by
      by_contra hN
      have hUnion : Icc (0:ℝ) a ∪ Ioi a = Ici 0 := by
        ext x
        simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
        constructor
        · rintro (⟨hx,_⟩|hx)
          · exact hx
          · exact ha.le.trans hx.le
        · intro hx
          rcases le_or_gt x a with h|h
          · exact Or.inl ⟨hx,h⟩
          · exact Or.inr h
      rw [← hUnion,lintegral_union measurableSet_Ioi
        (Set.disjoint_left.mpr (fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂))] at hInfinite
      exact (ENNReal.add_ne_top.mpr ⟨hT0,hN⟩) hInfinite
    have hIs (n : ℕ) : (∫⁻ s in I n, T s ∂volume) ≤ ENNReal.ofReal a * T (f n) := by
      have hvol : volume (I n) = ENNReal.ofReal a := by
        rw [show I n = Ioc (f n) (f (n+1)) from rfl,Real.volume_Ioc]
        congr 1
        simp only [f,Nat.cast_add,Nat.cast_one]
        ring
      calc
        _ ≤ ∫⁻ _ in I n, T (f n) ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (show MeasurableSet (I n) from measurableSet_Ioc) (μ := volume)] with s hs
          exact hT hs.1.le
        _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,hvol,mul_comm]
    have hSum : (∑' n, T (f n)) = ⊤ := by
      by_contra hn
      have he := ENNReal.tsum_le_tsum hIs
      rw [ENNReal.tsum_mul_left] at he
      rw [← hI,lintegral_iUnion (fun _ => measurableSet_Ioc) hIdis] at hTail
      exact (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) he) hTail
    have hJdis : Pairwise (fun i j => Disjoint (J i) (J j)) := by
      intro i j hne
      have hh (i j : ℕ) (h : i < j) : Disjoint (J i) (J j) := by
        apply Set.disjoint_left.mpr
        intro s hi hj
        have h₁ : s ≤ (i:ℝ)*a+d := hi.2
        have h₂ : (j:ℝ)*a < s := hj.1
        have h₃ : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        have h₄ := mul_le_mul_of_nonneg_right h₃ ha.le
        linarith
      exact (lt_or_gt_of_ne hne).elim (hh i j) (fun h => (hh j i h).symm)
    have hJs (n : ℕ) :
        ENNReal.ofReal b * ENNReal.ofReal d * T (f n) ≤ ∫⁻ s in J n, T s * G s ∂volume := by
      have hv : volume (J n) = ENNReal.ofReal d := by
        rw [show J n = Ioc ((n:ℝ)*a) ((n:ℝ)*a+d) from rfl,Real.volume_Ioc]
        simp
      calc
        _ = ∫⁻ _ in J n, T (f n) * ENNReal.ofReal b ∂volume := by
          rw [lintegral_const,Measure.restrict_apply_univ,hv]
          ac_rfl
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (show MeasurableSet (J n) from measurableSet_Ioc) (μ := volume)] with s hs
          have h : s ≤ f n := by
            have he : s ≤ (n:ℝ)*a+d := hs.2
            dsimp [f]
            linarith
          exact mul_le_mul' (hT h) (hWindow n s hs)
    have hBig (n : ℕ) : J n ⊆ Ici (0:ℝ) := by
      intro x hx
      have h : (n:ℝ)*a < x := hx.1
      exact (mul_nonneg (Nat.cast_nonneg n) ha.le).trans h.le
    apply top_unique
    calc
      ⊤ = ∑' n, ENNReal.ofReal b * ENNReal.ofReal d * T (f n) := by
        rw [ENNReal.tsum_mul_left,hSum,ENNReal.mul_top]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr hb).ne' (ENNReal.ofReal_pos.mpr hd).ne'
      _ ≤ ∑' n, ∫⁻ s in J n, T s * G s ∂volume := ENNReal.tsum_le_tsum hJs
      _ = ∫⁻ s in ⋃ n, J n, T s * G s ∂volume :=
        (lintegral_iUnion (fun _ => measurableSet_Ioc) hJdis _).symm
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono (iUnion_subset hBig) le_rfl) le_rfl
  have positiveSupportHarmonicMaximumVanishesUnderInfiniteTailV1
      (A : Measure ℝ) [IsProbabilityMeasure A] (a : ℝ) (ha : 0 < a) (haS : a ∈ A.support)
      (T : ℝ → ENNReal) (hT : Antitone T) (htop : T 0 ≠ ⊤)
      (hInf : (∫⁻ s in Ici (0:ℝ), T s ∂volume) = ⊤)
      (g : ℝ → ℝ) (hg : UniformContinuous g) (M : ℝ)
      (hRange : ∀ x, 0 ≤ g x ∧ g x ≤ M) (hAt : g 0 = M)
      (hHarm : ∀ x : ℝ, g x = ∫ y, g (x-y) ∂A)
      (hFin : (∫⁻ s in Ici (0:ℝ), T s * ENNReal.ofReal (g (-s)) ∂volume) ≠ ⊤) :
      M = 0 := by
    by_contra hne
    have hm : 0 < M := lt_of_le_of_ne ((hRange 0).1.trans (hRange 0).2) (Ne.symm hne)
    obtain ⟨δ,hδ,hClose⟩ := Metric.uniformContinuous_iff.mp hg (M/2) (half_pos hm)
    let d := min a (δ/2)
    have hd : 0 < d := lt_min ha (half_pos hδ)
    have hda : d ≤ a := min_le_left _ _
    have hdd : d < δ := (min_le_right a (δ/2)).trans_lt (half_lt_self hδ)
    have hp := maximalRenewalHarmonicValuePropagatesAlongSupportV1 A g hg.continuous M hRange hHarm a haS 0 hAt
    apply hFin
    apply periodicPositiveLowerWindowsAgainstInfiniteMonotoneTailDivergeV1 T (fun s => ENNReal.ofReal (g (-s)))
      hT htop hInf a d (M/2) ha hd hda (half_pos hm)
    intro n t ht
    have h1 : (n:ℝ)*a < t := ht.1
    have h2 : t ≤ (n:ℝ)*a + d := ht.2
    have hdist : dist (-t) (0-(n:ℝ)*a) < δ := by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hcl := hClose hdist
    rw [Real.dist_eq,hp n,abs_lt] at hcl
    exact ENNReal.ofReal_le_ofReal (by linarith [hcl.1])
  have exists_subseq_tendsto_of_equicont_unit
      (u : ℕ → ℝ → ℝ)
      (hBdd : ∀ k t, 0 ≤ u k t ∧ u k t ≤ 1)
      (hEqui : ∀ ε > 0, ∃ δ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t1 t2 : ℝ, |t1 - t2| < δ →
        |u k t1 - u k t2| < ε) :
      ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
        StrictMono φ ∧
        (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧
        Continuous g ∧
        (∀ t, Tendsto (fun k => u (φ k) t) atTop (𝓝 (g t))) := by
    classical
    obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
    have hStep : ∀ (n : ℕ) (s : ℕ → ℕ), StrictMono s →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ L ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun k => u (s (τ k)) (q n)) atTop (𝓝 L) := by
      intro n s _
      have hmem : ∀ k, u (s k) (q n) ∈ Set.Icc (0 : ℝ) 1 := fun k => hBdd (s k) (q n)
      obtain ⟨L, hL, τ, hτ_mono, hτ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
      exact ⟨τ, hτ_mono, L, hL, hτ_lim⟩
    let stepFn : (n : ℕ) → {s : ℕ → ℕ // StrictMono s} → {s : ℕ → ℕ // StrictMono s} :=
      fun n s =>
        let h := hStep n s.1 s.2
        ⟨s.1 ∘ h.choose, s.2.comp h.choose_spec.1⟩
    let chain : ℕ → {s : ℕ → ℕ // StrictMono s} :=
      Nat.rec (⟨id, strictMono_id⟩) stepFn
    have hChain_lim : ∀ n : ℕ, ∃ L : ℝ,
        Tendsto (fun k => u ((chain (n + 1)).1 k) (q n)) atTop (𝓝 L) := fun n => by
      have h := hStep n (chain n).1 (chain n).2
      obtain ⟨L, _, hlim⟩ := h.choose_spec.2
      exact ⟨L, hlim⟩
    have hSub : ∀ n d : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (chain (n + d)).1 = (chain n).1 ∘ ψ := by
      intro n d
      induction d with
      | zero => exact ⟨id, strictMono_id, rfl⟩
      | succ d ih =>
          obtain ⟨ψ, hψ_mono, hψ_eq⟩ := ih
          let h := hStep (n + d) (chain (n + d)).1 (chain (n + d)).2
          refine ⟨ψ ∘ h.choose, hψ_mono.comp h.choose_spec.1, ?_⟩
          ext k
          change (chain (n + d)).1 (h.choose k) = (chain n).1 (ψ (h.choose k))
          exact congrFun hψ_eq (h.choose k)
    let φ : ℕ → ℕ := fun k => (chain (k + 1)).1 k
    have hφ_mono : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      dsimp only [φ]
      obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hSub (k + 1) 1
      have h1 : (chain (k + 2)).1 (k + 1) = (chain (k + 1)).1 (ψ (k + 1)) := congrFun hψ_eq (k + 1)
      rw [h1]
      exact (chain (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hψ_mono.id_le (k + 1)))
    have hConv_rat : ∀ r : ℚ, ∃ L : ℝ, Tendsto (fun k => u (φ k) (r : ℝ)) atTop (𝓝 L) := by
      intro r
      obtain ⟨n, rfl⟩ := hq_surj r
      obtain ⟨L, hL⟩ := hChain_lim n
      refine ⟨L, ?_⟩
      have hTail : ∀ k ≥ n, ∃ m ≥ k, φ k = (chain (n + 1)).1 m := by
        intro k hk
        obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hSub (n + 1) (k - n)
        have hidx : n + 1 + (k - n) = k + 1 := by omega
        rw [hidx] at hψ_eq
        exact ⟨ψ k, hψ_mono.id_le k, congrFun hψ_eq k⟩
      rw [Metric.tendsto_atTop] at hL ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hL ε hε
      refine ⟨max N n, fun k hk => ?_⟩
      obtain ⟨m, hmk, hEq⟩ := hTail k (le_trans (le_max_right _ _) hk)
      rw [hEq]
      exact hN m (le_trans (le_trans (le_max_left _ _) hk) hmk)
    have hCauchy : ∀ t : ℝ, CauchySeq (fun k => u (φ k) t) := by
      intro t
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨δ, hδ, K, hK⟩ := hEqui (ε / 3) (by positivity)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
      have htr : |t - (r : ℝ)| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      obtain ⟨L, hL⟩ := hConv_rat r
      have hCr := hL.cauchySeq
      rw [Metric.cauchySeq_iff] at hCr
      obtain ⟨N1, hN1⟩ := hCr (ε / 3) (by positivity)
      refine ⟨max K N1, fun m hm n hn => ?_⟩
      have hmK : K ≤ φ m := le_trans (le_max_left _ _) (le_trans hm (hφ_mono.id_le m))
      have hnK : K ≤ φ n := le_trans (le_max_left _ _) (le_trans hn (hφ_mono.id_le n))
      have h1 : |u (φ m) t - u (φ m) (r : ℝ)| < ε / 3 := hK (φ m) hmK t r htr
      have h2 : |u (φ m) (r : ℝ) - u (φ n) (r : ℝ)| < ε / 3 := by
        simpa [Real.dist_eq] using hN1 m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
      have h3 : |u (φ n) (r : ℝ) - u (φ n) t| < ε / 3 := by
        rw [abs_sub_comm]; exact hK (φ n) hnK t r htr
      rw [Real.dist_eq]
      have htri : |u (φ m) t - u (φ n) t| ≤
          |u (φ m) t - u (φ m) (r : ℝ)| + |u (φ m) (r : ℝ) - u (φ n) (r : ℝ)| +
            |u (φ n) (r : ℝ) - u (φ n) t| := by
        calc |u (φ m) t - u (φ n) t|
            = |(u (φ m) t - u (φ m) (r : ℝ)) + ((u (φ m) (r : ℝ) - u (φ n) (r : ℝ)) +
                (u (φ n) (r : ℝ) - u (φ n) t))| := by ring_nf
          _ ≤ |u (φ m) t - u (φ m) (r : ℝ)| + |(u (φ m) (r : ℝ) - u (φ n) (r : ℝ)) +
                (u (φ n) (r : ℝ) - u (φ n) t)| := abs_add_le _ _
          _ ≤ |u (φ m) t - u (φ m) (r : ℝ)| +
                (|u (φ m) (r : ℝ) - u (φ n) (r : ℝ)| + |u (φ n) (r : ℝ) - u (φ n) t|) := by
                gcongr; exact abs_add_le _ _
          _ = _ := by ring
      linarith
    have hConv : ∀ t : ℝ, ∃ L : ℝ, Tendsto (fun k => u (φ k) t) atTop (𝓝 L) := fun t =>
      cauchySeq_tendsto_of_complete (hCauchy t)
    let g : ℝ → ℝ := fun t => (hConv t).choose
    have hg_lim : ∀ t, Tendsto (fun k => u (φ k) t) atTop (𝓝 (g t)) := fun t => (hConv t).choose_spec
    have hg_bdd : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t =>
      ⟨ge_of_tendsto (hg_lim t) (Filter.Eventually.of_forall fun k => (hBdd (φ k) t).1),
       le_of_tendsto (hg_lim t) (Filter.Eventually.of_forall fun k => (hBdd (φ k) t).2)⟩
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]
      intro t ε hε
      obtain ⟨δ, hδ, K, hK⟩ := hEqui (ε / 2) (by positivity)
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rw [Real.dist_eq] at hs ⊢
      have hDiff : Tendsto (fun k => |u (φ k) s - u (φ k) t|) atTop (𝓝 |g s - g t|) :=
        ((hg_lim s).sub (hg_lim t)).abs
      have hle : |g s - g t| ≤ ε / 2 :=
        le_of_tendsto hDiff (Filter.eventually_atTop.mpr ⟨K, fun k hk =>
          (hK (φ k) (le_trans hk (hφ_mono.id_le k)) s t hs).le⟩)
      linarith
    exact ⟨φ, g, hφ_mono, hg_bdd, hg_cont, hg_lim⟩
  have hBdd_above : IsBoundedUnder (· ≤ ·) atTop Z :=
    ⟨1,Filter.eventually_map.mpr (Eventually.of_forall fun x => (hB x).2)⟩
  have hBdd_below : IsBoundedUnder (· ≥ ·) atTop Z :=
    ⟨0,Filter.eventually_map.mpr (Eventually.of_forall fun x => (hB x).1)⟩
  set M : ℝ := limsup Z atTop
  have hEx : ∀ k : ℕ, ∃ x : ℝ, (k:ℝ) ≤ x ∧ M - 1/((k:ℝ)+1) < Z x := by
    intro k
    have hlt : M - 1/((k:ℝ)+1) < limsup Z atTop := by
      have : 0 < 1/((k:ℝ)+1) := by positivity
      linarith
    have hh := frequently_lt_of_lt_limsup (f := atTop) (u := Z) hBdd_below.isCoboundedUnder_le hlt
    rw [Filter.frequently_atTop] at hh
    exact hh (k:ℝ)
  choose x hxG hxL using hEx
  have hx : Tendsto x atTop atTop := tendsto_atTop_mono hxG tendsto_natCast_atTop_atTop
  let u (k : ℕ) (t : ℝ) := Z (x k + t)
  have heu : ∀ ε > 0, ∃ δ > 0, ∃ k : ℕ, ∀ n ≥ k, ∀ s t : ℝ,
      |s-t| < δ → |u n s-u n t| < ε := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
    refine ⟨δ,hδ,0,fun n _ s t hst => ?_⟩
    have hd : dist (x n+s) (x n+t) < δ := by simpa only [Real.dist_eq,add_sub_add_left_eq_sub] using hst
    simpa only [Real.dist_eq,u] using h hd
  obtain ⟨φ,g,hφ,hgB,hgC,hlim⟩ := exists_subseq_tendsto_of_equicont_unit u (fun k t => hB _) heu
  have hxφ := hx.comp hφ.tendsto_atTop
  have hUpper (t : ℝ) : g t ≤ M := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := eventually_lt_of_limsup_lt (show limsup Z atTop < M+ε by linarith) hBdd_above
    have hv := (tendsto_atTop_add_const_right atTop t hxφ).eventually hev
    exact le_of_tendsto (hlim t) (hv.mono fun _ h => h.le)
  have h0 : g 0 = M := by
    apply (hUpper 0).antisymm
    have hl : Tendsto (fun k : ℕ => M-1/((φ k:ℝ)+1)) atTop (𝓝 M) := by
      have h1 : Tendsto (fun j : ℕ => M-1/((j:ℝ)+1)) atTop (𝓝 M) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact h1.comp hφ.tendsto_atTop
    apply le_of_tendsto_of_tendsto hl (hlim 0)
    exact Eventually.of_forall fun k => by simpa only [u,add_zero] using (hxL (φ k)).le
  have hgU : UniformContinuous g := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ,hδ,n,hn⟩ := heu (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun {s t} hst => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have H := ((hlim s).sub (hlim t)).abs
    have hLe : |g s-g t| ≤ ε/2 := le_of_tendsto H <| Filter.eventually_atTop.mpr
      ⟨n,fun k hk => (hn (φ k) (hk.trans (hφ.id_le k)) s t hst).le⟩
    linarith
  have hgH (t : ℝ) : g t = ∫ y, g (t-y) ∂A := by
    have hR : Tendsto (fun k => ∫ y, Z (x (φ k) + t - y) ∂A) atTop (𝓝 (∫ y, g (t-y) ∂A)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
      · intro k
        exact (hUC.continuous.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · exact integrable_const _
      · intro k
        exact Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hB _).1]; exact (hB _).2
      · exact Eventually.of_forall fun y => by simpa only [u,add_sub_assoc] using hlim (t-y)
    have hev := (tendsto_atTop_add_const_right atTop t hxφ).eventually hHarm
    apply tendsto_nhds_unique (hlim t)
    apply hR.congr'
    filter_upwards [hev] with n hn
    exact hn.symm
  let D (k : ℕ) (s : ℝ) := T s * ENNReal.ofReal (Z (x (φ k)-s))
  have hFin : (∫⁻ s in Ici (0:ℝ), T s * ENNReal.ofReal (g (-s)) ∂volume) ≤ K := by
    have hPoint (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
        T s * ENNReal.ofReal (g (-s)) = liminf (fun k => D k s) atTop := by
      apply Eq.symm
      apply Tendsto.liminf_eq
      apply ENNReal.Tendsto.const_mul
      · simpa only [D,u,sub_eq_add_neg,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim (-s))
      · exact Or.inr (ne_top_of_le_ne_top htop (hT hs))
    rw [setLIntegral_congr_fun measurableSet_Ici hPoint]
    calc
      _ ≤ liminf (fun k => ∫⁻ s in Ici (0:ℝ), D k s ∂volume) atTop := lintegral_liminf_le fun k =>
        hT.measurable.mul (ENNReal.measurable_ofReal.comp (hUC.continuous.measurable.comp (measurable_const.sub measurable_id)))
      _ ≤ K := by
        apply liminf_le_of_frequently_le'
        exact (Eventually.of_forall fun k : ℕ => hTest (x (φ k))).frequently
  have hM : M = 0 := positiveSupportHarmonicMaximumVanishesUnderInfiniteTailV1 A a ha haS T hT htop hInf
    g hgU M (fun t => ⟨(hgB t).1,hUpper t⟩) h0 hgH (ne_top_of_le_ne_top hK hFin)
  apply tendsto_of_le_liminf_of_limsup_le _ _ hBdd_above hBdd_below
  · exact le_liminf_of_le hBdd_above.isCoboundedUnder_ge (Eventually.of_forall fun t => (hB t).1)
  · exact hM.le
