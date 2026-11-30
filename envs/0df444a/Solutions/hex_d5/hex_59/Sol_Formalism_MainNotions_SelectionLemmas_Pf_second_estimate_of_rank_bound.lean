-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.second_estimate_of_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:33.559769+00:00
-- url     : https://prove2.me/submissions/e8a0a76d-8754-44e9-bba6-07c345e1eab6

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Theorems.hex_70.hex_d3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degSet_finite
import Theorems.hex_c5.hex_9e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_nonempty_dvr_setting_of_standard
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C₀ Crk : ℝ) (hC₀ : 0 < C₀) (hCrk : 0 < Crk)
    (hDeg : RestDeg) (hSel : RestSel) (hRank : AdmB D → RestRank C₀ Crk) : SecondPartClosed D := by
  intro hAdm
  refine ⟨C₀, hC₀, fun CLa Ck hCLa hCk => ⟨Crk, 10, hCrk, by norm_num, ?_⟩⟩
  intro p n' _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jW w hSet hp13 r K _ _ hr2 F deg L₁ N₁ Ns E₀ mStar E' a Y Q
    hV hdeg hcard hNsN₁ hNsN hNsK htw hY hP1 hP2 hE' hP3
  obtain ⟨S⟩ := nonempty_dvr_setting_of_standard hSet
  let X : Dat n' r := ⟨F, deg, L₁, N₁, Ns, E₀, mStar, E', a, Y, Q, CLa, Ck⟩
  have hX : X.Hyp p K :=
    ⟨hSet.1.prime, hSet.1.even, hp13, hr2, hV, hdeg, hcard, hNsN₁, hNsN, hNsK, htw, hY, hP1, hP2, hE', hP3⟩
  have hrk := hRank hAdm p n' r K X O S hX hCLa hCk
  have hdg := hDeg p n' r K X O hX (hC₀.le.trans hCLa)
  obtain ⟨Sg, hle, hT, hb, hfr⟩ := hSel O (Fin n' × Fin (r + K)) _ (degSet_finite n' (r + K) X.d) (X.gen p K O)
    (fun g hg => by obtain ⟨x, -, l, -, -, h⟩ := hg; exact h)
  have hrk' : ((p : ℝ) ^ n') ^ (-((r * K : ℕ) : ℤ)) * X.bound K Crk ≤ (Module.finrank O Sg : ℝ) := by
    rw [hfr]; exact hrk
  refine ⟨⟨Sg, hle, hT, hb, hrk', ?_⟩, hdg⟩
  intro FFq _ _ hcardF
  have h6 : Fintype.card FFq ^ (r * (r + K - r)) ≤ nPl FFq (r + K) r :=
    hAdm.2.2.2.2.2.1 FFq (r + K) r (Nat.le_add_right r K)
  rw [hcardF, Nat.add_sub_cancel_left] at h6
  have hq : (0 : ℝ) < ((p : ℝ) ^ n') ^ (r * K) := by
    have : (0 : ℝ) < p := by exact_mod_cast hSet.1.prime.pos
    positivity
  have h6' : ((p : ℝ) ^ n') ^ (r * K) ≤ (nPl FFq (r + K) r : ℝ) := by exact_mod_cast h6
  have hn : (0 : ℝ) < (nPl FFq (r + K) r : ℝ) := lt_of_lt_of_le hq h6'
  rcases le_or_gt (X.bound K Crk) 0 with hb0 | hb0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hb0 hn.le) (Nat.cast_nonneg _)
  · refine le_trans ?_ hrk'
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hq h6') hb0.le
end Formalism.MainNotions.SelectionLemmas.Pf
