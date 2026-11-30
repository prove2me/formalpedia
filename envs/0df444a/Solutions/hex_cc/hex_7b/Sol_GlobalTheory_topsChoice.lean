-- Prove2me | solution 1 for GlobalTheory.topsChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:13:28.202835+00:00
-- url     : https://prove2.me/submissions/3c43dba5-7502-4b86-94bf-e1a85a6584d4

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_b8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChoiceOfTopsStatement
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParameterInequalitiesGoodStatement
import Definitions.hex_2a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BernEqProd
import Theorems.hex_f6.hex_31.Thm_GlobalTheory_TopsChoice_orbit_sum
import Theorems.hex_08.hex_d7.Thm_Formalism_FrobeniusOrbits_hostTops
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_T_choice_of_tops
import Theorems.hex_76.hex_c8.Thm_GlobalTheory_T_parameter_inequalities_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory
open GlobalTheory.TopsChoice
namespace GlobalTheory
theorem _root_.solution : ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ Cb x₀ : ℝ, 0 < Cb ∧ ∀ s : Scale, s.eps = eps → x₀ ≤ s.x → ∀ e L₂ : ℕ, s.x ^ Formalism.MainNotions.G.hG s / 2 ≤ ((2 ^ e : ℕ) : ℝ) → ((2 ^ e : ℕ) : ℝ) ≤ 2 * s.x ^ Formalism.MainNotions.G.hG s → (L₂ : ℝ) ≤ 1242 / eps → ∀ bs : ZMod (2 ^ e) → ZMod (2 ^ e) → ZMod (2 ^ e), (∀ h t, ∃ i : ℕ, bs h t + i • h = t) → (∀ h t, bs h (t + h) = bs h t) → ∀ (PP : Finset ℕ) (hp : ℕ → ZMod (2 ^ e)) (ω : ℕ → ℝ), (∀ p, 0 ≤ ω p) → (∀ p ∈ PP, s.x ^ (eps / 4) ≤ (addOrderOf (hp p) : ℝ)) → ∃ TT : Finset (ZMod (2 ^ e)), s.delta1 * ((2 ^ e : ℕ) : ℝ) / 2 ≤ (TT.card : ℝ) ∧ (TT.card : ℝ) ≤ 2 * s.delta1 * ((2 ^ e : ℕ) : ℝ) ∧ ∑ p ∈ PP, ω p * (({t : ZMod (2 ^ e) | t ∈ TT ∧ ¬ Formalism.MainNotions.G.IsGoodOrbit (addOrderOf (hp p)) (Finset.univ.filter (fun i : Fin (addOrderOf (hp p)) => bs (hp p) t + (i : ℕ) • hp p ∈ TT)) L₂ (Formalism.MainNotions.G.KG s) (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x}.ncard : ℕ) : ℝ) ≤ 4 * (Cb * s.x ^ (-2 : ℝ)) * s.delta1 * ((2 ^ e : ℕ) : ℝ) * ∑ p ∈ PP, ω p := by
  classical
  intro eps he he'
  obtain ⟨Cb, x₀, hCb, hnum⟩ := GlobalTheory.T.parameter_inequalities_good eps he he'
  refine ⟨Cb, max x₀ 32, hCb, ?_⟩
  intro s hs hx e L₂ hlo hhi hL bs hbs _ PP hp ω hω hPP
  have hx1 : 1 < s.x := s.one_lt_alt
  have hx0 : 0 < s.x := by linarith
  have hx32 : 32 ≤ s.x := le_trans (le_max_right _ _) hx
  have hδ : 0 < s.delta1 := Real.rpow_pos_of_pos hx0 _
  have hδ1 : s.delta1 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by have := s.eps_pos; linarith)
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  have hcard : Fintype.card (ZMod (2 ^ e)) = 2 ^ e := ZMod.card _
  have h16 : 16 ≤ s.delta1 * (Fintype.card (ZMod (2 ^ e)) : ℝ) := by
    rw [hcard]
    have h1 : s.x ≤ s.delta1 * s.x ^ Formalism.MainNotions.G.hG s := by
      unfold Scale.delta1 Formalism.MainNotions.G.hG
      rw [← Real.rpow_add hx0]
      calc s.x = s.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le (by have := s.eps_pos; linarith)
    have := mul_le_mul_of_nonneg_left hlo hδ.le
    linarith
  have hβ : 0 ≤ Cb * s.x ^ (-2 : ℝ) := by positivity
  obtain ⟨T, hT1, hT2, hT3⟩ := Formalism.FrobeniusOrbits.hostTops (ZMod (2 ^ e)) PP s.delta1 (Cb * s.x ^ (-2 : ℝ))
    (fun p => ω p)
    (fun p t T => ¬ Formalism.MainNotions.G.IsGoodOrbit (addOrderOf (hp p)) (Finset.univ.filter
      (fun i : Fin (addOrderOf (hp p)) => bs (hp p) t + (i : ℕ) • hp p ∈ T)) L₂ (Formalism.MainNotions.G.KG s)
      (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x)
    hδ hδ1 hβ (fun p => hω p) h16 (by
      intro p t
      have hn : ((addOrderOf (hp p) : ℕ) : ℝ) ≤ 2 * s.x ^ Formalism.MainNotions.G.hG s := by
        refine le_trans ?_ hhi
        exact Nat.cast_le.mpr (addOrderOf_le_card_univ.trans hcard.le)
      obtain ⟨h1, h2⟩ := hnum s hs (le_trans (le_max_left _ _) hx) (addOrderOf (hp p)) L₂
        (hPP p p.2) hn hL
      obtain ⟨i₀, hi₀, hsum⟩ := orbit_sum s.delta1 (bs (hp p) t) (hp p) t (hbs _ _)
        (fun T => ¬ Formalism.G0.GoodOrbitIntervalTileCondition (addOrderOf (hp p)) T L₂ (Formalism.MainNotions.G.KG s) (Formalism.MainNotions.G.rG s)
          (Formalism.MainNotions.G.goodU s.delta1) (Formalism.MainNotions.G.orbitSmallMultiplicity (Formalism.MainNotions.G.rG s) (Formalism.MainNotions.G.hG s) s.x)
          (Formalism.MainNotions.G.goodG' (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x)
          (Formalism.MainNotions.G.orbitWindowCount (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x))
      have hu : 1 ≤ Formalism.MainNotions.G.goodU s.delta1 := Nat.ceil_pos.mpr (by positivity)
      have h3 := GlobalTheory.T.choice_of_tops (addOrderOf (hp p)) s.delta1 L₂ (Formalism.MainNotions.G.KG s) (Formalism.MainNotions.G.rG s)
        (Formalism.MainNotions.G.goodU s.delta1) (Formalism.MainNotions.G.orbitSmallMultiplicity (Formalism.MainNotions.G.rG s) (Formalism.MainNotions.G.hG s) s.x)
        (Formalism.MainNotions.G.goodG' (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x)
        (Formalism.MainNotions.G.orbitWindowCount (Formalism.MainNotions.G.rG s) s.delta1 (Formalism.MainNotions.G.hG s) s.x) i₀ hδ.le hδ1
        (Nat.le_add_left 1 _) hu h1 hi₀
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h3.trans h2) hδ.le)
      rw [← hsum]
      unfold Formalism.MainNotions.G.IsGoodOrbit
      convert rfl)
  rw [hcard] at hT1 hT2 hT3
  refine ⟨T, hT1, hT2, ?_⟩
  rw [← Finset.sum_coe_sort PP, ← Finset.sum_coe_sort PP ω]
  refine le_trans (le_of_eq ?_) hT3
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
end GlobalTheory
