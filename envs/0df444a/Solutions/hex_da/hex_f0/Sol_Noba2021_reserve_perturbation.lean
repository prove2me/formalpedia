-- Prove2me | solution 1 for Noba2021.reserve_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:38:14.9151+00:00
-- url     : https://prove2.me/submissions/e2dc0f13-9478-4b68-8626-96929c976323

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_db.hex_bc.Thm_Noba2021_Bridges_orderedBandPathComparison
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_7c.hex_86.Thm_Noba2021_Bridges_sameBandRegulatorIncrements
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a x ε : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ a) :
    let π := barrier M a x
    let ρ := barrier M a (x+ε)
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω - π.L t ω) ∧ Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, ρ.L t ω - π.L t ω ∈ Icc 0 ε ∧ π.R t ω - ρ.R t ω ∈ Icc 0 ε ∧
        reserve M (x+ε) ρ t ω - reserve M x π t ω ∈ Icc 0 ε := by
  dsimp only
  let π := barrier M a x
  let ρ := barrier M a (x+ε)
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hρ := (Noba2021.reflection_exists P F M a (x+ε) (Or.inl ha)).1
  have h0π := Noba2021.Bridges.barrierTimeZeroClip M a x π hπ
  have h0ρ := Noba2021.Bridges.barrierTimeZeroClip M a (x+ε) ρ hρ
  filter_upwards [hπ.1.2.2,hρ.1.2.2,hπ.2,hρ.2,M.levy.cadlag_ae,h0π,h0ρ] with ω p q rp rq hX hp0 hq0
  let X : ℝ≥0 → ℝ := fun t => x + M.X t ω
  let W : ℝ≥0 → ℝ := fun t => x + ε + M.X t ω
  let Y : ℝ → ℝ := fun t => if t < 0 then 0 else X t.toNNReal
  let T : ℝ → ℝ := fun t => if t < 0 then 0 else W t.toNNReal
  let Z : ℝ → ℝ := fun t => Y t + ε
  obtain ⟨U,L,hU0,hL0,hUL,hb₁,hUs,hLs,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle X _ _ a ha.le p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 rp.1 rp.2.1 rp.2.2.1 rp.2.2.2
  obtain ⟨U',L',hU0',hL0',hUL',hb₂,hUs',hLs',_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle W _ _ a ha.le q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2 rq.1 rq.2.1 rq.2.2.1 rq.2.2.2
  have hz (t : ℝ) (ht : 0 ≤ t) : Z t = T t := by
    simp only [Z,Y,T,if_neg ht.not_gt,X,W]; ring
  have hb' (t : ℝ) : Z t-U' t+L' t ∈ Icc 0 a := by
    rcases lt_or_ge t 0 with ht | ht
    · simp [Z,Y,ht,hU0' t ht,hL0' t ht,he,show ε ≤ a by linarith]
    · rw [hz t ht]; exact hb₂ t
  have hU' : U'.measure {t | Z t-U' t+L' t < a} = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {t | T t-U' t+L' t < a}) ?_
      (measure_union_null (Noba2021.Bridges.atomStieltjesBridge U' hU0').2 hUs')
    intro t ht
    by_cases h : t < 0
    · exact Or.inl h
    · change Z t-U' t+L' t < a at ht
      rw [hz t (le_of_not_gt h)] at ht
      exact Or.inr ht
  have hL' : L'.measure {t | 0 < Z t-U' t+L' t} = 0 := by
    refine measure_mono_null (t := Iio 0 ∪ {t | 0 < T t-U' t+L' t}) ?_
      (measure_union_null (Noba2021.Bridges.atomStieltjesBridge L' hL0').2 hLs')
    intro t ht
    by_cases h : t < 0
    · exact Or.inl h
    · change 0 < Z t-U' t+L' t at ht
      rw [hz t (le_of_not_gt h)] at ht
      exact Or.inr ht
  have hpath := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX x a ha
  have hn : (-1:ℝ) < 0 := by norm_num
  have ho (t : ℝ) (ht : 0 ≤ t) : Y t-U t+L t ≤ Z t-U' t+L' t :=
    Noba2021.Bridges.orderedBandPathComparison Y ε 0 a 0 a (-1) le_rfl le_rfl
      U L U' L' (by simp [hU0 _ hn,hL0 _ hn,hU0' _ hn,hL0' _ hn,he])
      hb₁ hb' hLs hU' t (hn.le.trans ht)
  have hin (s t : ℝ≥0) (hst : s ≤ t) : U t-U s ≤ U' t-U' s ∧ L' t-L' s ≤ L t-L s :=
    Noba2021.Bridges.sameBandRegulatorIncrements Y Z a ε ha hpath.rc hpath.ll
      (fun _ _ => rfl) U L U' L' hb₁ hb' hUs hU' hLs hL' ho (s:ℝ) (t:ℝ) s.coe_nonneg
      (by exact_mod_cast hst)
  have hmoL : Monotone (fun t => ρ.L t ω - π.L t ω) := by
    intro s t ht
    have hh := (hin s t ht).1
    rw [(hUL' t).1,(hUL' s).1,(hUL t).1,(hUL s).1] at hh
    linarith
  have hmoR : Monotone (fun t => π.R t ω - ρ.R t ω) := by
    intro s t ht
    have hh := (hin s t ht).2
    rw [(hUL' t).2,(hUL' s).2,(hUL t).2,(hUL s).2] at hh
    linarith
  refine ⟨hmoL,hmoR,fun t => ?_⟩
  have hpL : π.L 0 ω = 0 := hp0.1.trans (max_eq_left (by linarith))
  have hpR : π.R 0 ω = 0 := hp0.2.trans (max_eq_left (by linarith))
  have hqL : ρ.L 0 ω = 0 := hq0.1.trans (max_eq_left (by linarith))
  have hqR : ρ.R 0 ω = 0 := hq0.2.trans (max_eq_left (by linarith))
  have hL : 0 ≤ ρ.L t ω - π.L t ω := by simpa only [hpL,hqL,sub_zero] using hmoL (show 0 ≤ t from bot_le)
  have hR : 0 ≤ π.R t ω - ρ.R t ω := by simpa only [hpR,hqR,sub_zero] using hmoR (show 0 ≤ t from bot_le)
  have hol := ho (t:ℝ) t.coe_nonneg
  rw [hz _ t.coe_nonneg] at hol
  have hs : reserve M x π t ω ≤ reserve M (x+ε) ρ t ω := by
    simpa only [Y,T,X,W,if_neg t.coe_nonneg.not_gt,Real.toNNReal_coe,(hUL t).1,(hUL t).2,
      (hUL' t).1,(hUL' t).2,reserve,π,ρ] using hol
  unfold reserve at hs ⊢
  exact ⟨⟨hL,by linarith⟩,⟨hR,by linarith⟩,⟨by linarith,by linarith⟩⟩
