-- Prove2me | solution 1 for Kyprianou.Ch03.supInfDuality_cadlagDyadicExtremaLimit
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:25:10.844522+00:00
-- url     : https://prove2.me/submissions/9be61dbd-ed3e-48cb-a835-c70388917a45

import Mathlib
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_bdd
    (f : NNReal → ℝ) (hf : IsCadlag f) (t : NNReal) :
    BddAbove (f '' Set.Icc 0 t) := by
  refine isCompact_Icc.induction_on (p := fun s => BddAbove (f '' s)) ?_ ?_ ?_ ?_
  · simp
  · intro s s' hss' hs'
    exact hs'.mono (image_mono hss')
  · intro s s' hs hs'
    rw [image_union]
    exact hs.union hs'
  · intro x _
    obtain ⟨h1, l, h2⟩ := hf x
    have a1 : {y | f y < max (f x + 1) (l + 1)} ∈ 𝓝[≥] x := by
      have := h1.eventually (eventually_lt_nhds (show f x < f x + 1 by linarith))
      filter_upwards [this] with y hy using lt_max_of_lt_left hy
    have a2 : {y | f y < max (f x + 1) (l + 1)} ∈ 𝓝[<] x := by
      have := h2.eventually (eventually_lt_nhds (show l < l + 1 by linarith))
      filter_upwards [this] with y hy using lt_max_of_lt_right hy
    have a3 : {y | f y < max (f x + 1) (l + 1)} ∈ 𝓝 x := by
      rw [← nhdsLT_sup_nhdsGE]
      exact mem_sup.mpr ⟨a2, a1⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds a3, max (f x + 1) (l + 1), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact le_of_lt hy

theorem w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_sup
    (f : NNReal → ℝ) (hf : IsCadlag f) (t : NNReal) (ht : 0 < t) :
    Tendsto (fun n : ℕ => sSup (Set.range (fun i : Fin (2 ^ n + 1) =>
      f ((i.val : NNReal) * (t / ((2 ^ n : ℕ) : NNReal))))))
      atTop (nhds (sSup (f '' Set.Icc 0 t))) := by
  have hbdd := w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_bdd f hf t
  set h : ℕ → NNReal := fun n => t / ((2 ^ n : ℕ) : NNReal) with hh
  have hpos : ∀ n, 0 < h n := fun n => by
    simp only [hh]; positivity
  have hfull : ∀ n, ((2 ^ n : ℕ) : NNReal) * h n = t := fun n => by
    simp only [hh]
    exact mul_div_cancel₀ t (by positivity)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simp only [hh]
    push_cast
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hgrid : ∀ n (i : Fin (2 ^ n + 1)), ((i.val : NNReal) * h n) ∈ Set.Icc (0 : NNReal) t := by
    intro n i
    refine ⟨bot_le, ?_⟩
    rw [← hfull n]
    have : (i.val : NNReal) ≤ ((2 ^ n : ℕ) : NNReal) := by
      exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
    gcongr
  have hle : ∀ n, sSup (Set.range (fun i : Fin (2 ^ n + 1) => f ((i.val : NNReal) * h n))) ≤
      sSup (f '' Set.Icc 0 t) := by
    intro n
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact le_csSup hbdd ⟨_, hgrid n i, rfl⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup (by
      exact ⟨f 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩) ha
    set y : ℕ → NNReal := fun n => (⌈x / h n⌉₊ : NNReal) * h n with hy
    have hi : ∀ n, ⌈x / h n⌉₊ < 2 ^ n + 1 := by
      intro n
      rw [Nat.lt_succ_iff, Nat.ceil_le, div_le_iff₀ (hpos n), hfull n]
      exact hx.2
    have hy1 : ∀ n, x ≤ y n := by
      intro n
      simp only [hy]
      rw [← div_le_iff₀ (hpos n)]
      exact Nat.le_ceil _
    have hy2 : ∀ n, y n ≤ x + h n := by
      intro n
      simp only [hy]
      have h1 : (⌈x / h n⌉₊ : NNReal) ≤ x / h n + 1 := (Nat.ceil_lt_add_one bot_le).le
      calc (⌈x / h n⌉₊ : NNReal) * h n ≤ (x / h n + 1) * h n := by gcongr
        _ = x + h n := by rw [add_mul, div_mul_cancel₀ _ (hpos n).ne', one_mul]
    have hylim : Tendsto y atTop (𝓝 x) := by
      have : Tendsto (fun n => x + h n) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add hh0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hy1 hy2
    have hylim' : Tendsto y atTop (𝓝[≥] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hylim, Eventually.of_forall hy1⟩
    have hfy : Tendsto (fun n => f (y n)) atTop (𝓝 (f x)) := (hf x).1.tendsto.comp hylim'
    filter_upwards [hfy.eventually (eventually_gt_nhds hax)] with n hn
    refine lt_of_lt_of_le hn ?_
    exact le_csSup (Set.finite_range _).bddAbove ⟨⟨⌈x / h n⌉₊, hi n⟩, rfl⟩
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_le_of_lt (hle n) ha

theorem w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_neg
    {ι : Type} (g : ι → ℝ) :
    sInf (Set.range g) = - sSup (Set.range (fun i => - g i)) := by
  rw [Real.sInf_def]
  congr 2
  ext x
  simp only [Set.mem_range, Set.mem_neg]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩

theorem solution
    (f : NNReal → ℝ) (hf : IsCadlag f) (t : NNReal) (ht : 0 < t) :
    Tendsto (fun n : ℕ => sSup (Set.range (fun i : Fin (2 ^ n + 1) =>
      f ((i.val : NNReal) * (t / ((2 ^ n : ℕ) : NNReal))))))
      atTop (nhds (sSup (f '' Set.Icc 0 t))) ∧
    Tendsto (fun n : ℕ => sInf (Set.range (fun i : Fin (2 ^ n + 1) =>
      f ((i.val : NNReal) * (t / ((2 ^ n : ℕ) : NNReal))))))
      atTop (nhds (sInf (f '' Set.Icc 0 t))) := by
  refine ⟨w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_sup f hf t ht, ?_⟩
  have hg : IsCadlag (fun x => - f x) := by
    intro x
    obtain ⟨h1, l, h2⟩ := hf x
    exact ⟨h1.neg, -l, h2.neg⟩
  have h := (w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_sup _ hg t ht).neg
  have himg : (fun x => - f x) '' Set.Icc 0 t = -(f '' Set.Icc 0 t) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_neg.mpr ⟨x, hx, (neg_neg _).symm⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Set.mem_neg.mp hy
      exact ⟨x, hx, by show - f x = y; rw [hxy, neg_neg]⟩
  rw [himg, ← Real.sInf_def] at h
  refine h.congr fun n => ?_
  exact (w14_Kyprianou_Ch03_supInfDuality_cadlagDyadicExtremaLimit_neg _).symm
