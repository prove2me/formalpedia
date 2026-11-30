-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.moment_bound_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:06.653581+00:00
-- url     : https://prove2.me/submissions/b2951c0f-8265-485b-aaa8-0a8f9e564b04

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_26.hex_5d.Thm_Formalism_MainNotions_exp_one_le_b_rpow
import Theorems.hex_62.hex_20.Thm_Formalism_MainNotions_momArith
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
namespace Formalism.MainNotions
namespace AuxiliaryNormPrimes
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 Cq Ch Cs Cs' Cβ Cq0 Cr C2 C : ℝ)
    (hMom : MomNormR D large₂ C' Cl Cg cb Cu cT CT C0 Cn) (hS : MuSHaar D) (hStd : StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ)
    (hTF : TFrameOfHyp D large₂ C' Cl Cg cb Cu cT CT C0)
    (hRg : RangeOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Cs Cn Cq Cq0 Cr) (h93 : OnePlaceEstimates.SubmultiplicativeLocalNorm D Ch Cs Cq0 Cr C2)
    (hβ : 1 ≤ Cβ) (hCh : 0 ≤ Ch) (hC0 : Cβ * (C2 + Ch + 1) ≤ C) :
    AuxiliaryNormPrimes.ArchimedeanMomentBound D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 Cq C := by
  intro hH τ w w' hTT θ hθ W hW lam' hl A hA a q hq
  have hC : (large₂.sc.b ^ Cβ) ^ (C2 * ((2 * D.R.rS + 2 : ℕ) : ℝ)) * (1 + 1 / kaS D) ^ (2 * D.R.rS + 2) ≤
      large₂.sc.b ^ (C * (D.R.m : ℝ)) := by
    have hm : ((2 * D.R.rS + 2 : ℕ) : ℝ) = (D.R.m : ℝ) := by
      have h1 := dimS_eq D.R
      have h2 := D.R.two_le_m
      unfold Ranks.r at h1
      have h3 : 2 * D.R.rS + 2 = D.R.m := by omega
      exact_mod_cast h3
    have hb1 : 1 ≤ large₂.sc.b := by
      unfold Scale.b
      exact Real.one_le_exp (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one large₂.sc.one_lt_alt)) _)
    exact momArith hb1 (exp_one_le_b_rpow large₂ hβ) hCh (hStd hH τ w w').1.2.2.2.1
      (by rw [one_div]; exact (hStd hH τ w w').1.2.2.2.2.2.1) hm hC0
  have hT : 0 < Tr D w := Nat.cast_pos.2 hTT.1.pos
  have hT' : 0 < Tr D w' := Nat.cast_pos.2 hTT.2.1.pos
  have hb0 : 0 < large₂.sc.b := Real.exp_pos _
  obtain ⟨hStd1, -⟩ := hStd hH τ w w'
  have hka : 0 < kaS D := hStd1.2.2.2.1
  have hTzW : Tz D.R.k D.R.rS W.z = Tr D w := hW.2.2.2.2.1
  have hTzW' : Tz D.R.k D.R.rS W.z' = Tr D w' := hW.2.2.2.2.2.1
  obtain ⟨Bf, P, w0, hBf, hnorm, hP, hw0, hw0ne, hid⟩ := hMom hH τ w w' θ W hW lam' hl A hA hT hT'
  obtain ⟨bv, hbv, hShape, hrange⟩ := hRg hH τ w
  obtain ⟨hr1, hr2⟩ := hrange lam' q hl hq
  have h1k : 1 ≤ D.R.k := by
    have h1 : D.R.m ^ 4 ≤ D.R.f := hH.1.2.2.1
    have h2 : D.R.f ≤ D.R.k := hH.1.2.2.2.1
    have h3 : 1 ≤ D.R.m ^ 4 := Nat.one_le_pow _ _ (lt_of_lt_of_le (by norm_num) D.R.two_le_m)
    omega
  have hgg : 0 ≤ gg D := by unfold gg; positivity
  have hka0 : 0 < D.host.ka := by
    by_contra h
    exact absurd hka (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hgg))
  have hv : 0 < D.host.v := by
    unfold Host.ka at hka0
    by_contra h
    exact absurd hka0 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (not_lt.1 h)))
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hb0 _) hθ.1
  have hκ : 0 < kapN D θ := by
    unfold kapN
    exact ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hθ0)
  have e0 : (kaS D / kaS D) ^ (2 * D.R.rS) = 1 := by rw [div_self hka.ne', one_pow]
  have hLoc : LocOk D Ch Cs (toBesselK D τ w w' θ W lam' A hW hA hT hT') (lamD D τ) (kaS D) (large₂.sc.b ^ Cβ) (kaS D) := by
    refine ⟨h1k, rfl, rfl, hκ, ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
    · rw [e0, mul_one, mul_one]
      show StdHyp Ch Cs D.R.k D.R.rS (epsSH D.R) (lamD D τ) (uS D w τ) (uS D w' τ) (Tz D.R.k D.R.rS W.z)
        (Tz D.R.k D.R.rS W.z') (kaS D) (large₂.sc.b ^ Cβ)
      rw [hTzW, hTzW']
      exact hStd1
    · show 1 ≤ Tz D.R.k D.R.rS W.z * kaS D ^ (2 * D.R.rS)
      rw [hTzW]; exact hTF hH w
    · show 1 ≤ Tz D.R.k D.R.rS W.z' * kaS D ^ (2 * D.R.rS)
      rw [hTzW']; exact hTF hH w'
  have h := h93 (toBesselK D τ w w' θ W lam' A hW hA hT hT') (lamD D τ) (kaS D) (large₂.sc.b ^ Cβ) bv Bf W.μG
    (muS W.μW W.μN) W.νS P w0 0 hLoc.to0 hbv hShape hBf hW.2.2.2.2.2.2.1 (hS τ w w' θ W hW)
    hW.2.2.2.2.2.2.2.2.2.2.2.2.1 hnorm hP (Or.inl hw0) hw0ne
  have h4 := ((h.2.2.2 q hr1 hr2).1 a).1
  have hF : Measurable (fun l : Fin (D.R.rS + 1) → ℝ => ENNReal.ofReal (l a ^ (2 * q))) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply a).pow_const _)
  have hid' := hid (fun l => ENNReal.ofReal (l a ^ (2 * q))) hF
  rw [hid', mul_comm]
  refine mul_le_mul' (le_trans h4 (ENNReal.ofReal_le_ofReal ?_)) le_rfl
  have hH1 : 0 ≤ (large₂.sc.b ^ Cβ) ^ (C2 * ((2 * D.R.rS + 2 : ℕ) : ℝ)) * (1 + 1 / kaS D) ^ (2 * D.R.rS + 2) := by
    have : 0 < 1 / kaS D := by positivity
    positivity
  calc ((large₂.sc.b ^ Cβ) ^ (C2 * ((2 * D.R.rS + 2 : ℕ) : ℝ)) * (1 + 1 / kaS D) ^ (2 * D.R.rS + 2)) ^ (2 * q)
      ≤ (large₂.sc.b ^ (C * (D.R.m : ℝ))) ^ (2 * q) := pow_le_pow_left₀ hH1 hC _
    _ = large₂.sc.b ^ (2 * C * D.R.m * q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 1
        push_cast
        ring
end AuxiliaryNormPrimes
end Formalism.MainNotions
