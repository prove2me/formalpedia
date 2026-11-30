-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.stmtSZP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:31:34.75462+00:00
-- url     : https://prove2.me/submissions/b093d96e-0254-43cc-bc46-00265a64381f

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_28.hex_4f.Thm_Formalism_MainNotions_WeightDegreeSizes_isTopAt_tauOfTop
import Theorems.hex_89.hex_51.Thm_Formalism_MainNotions_WeightDegreeSizes_not_notTop
import Theorems.hex_7b.hex_0b.Thm_Formalism_MainNotions_WeightDegreeSizes_sum_top
import Theorems.hex_b0.hex_80.Thm_Formalism_MainNotions_WeightDegreeSizes_core_nontop
import Theorems.hex_47.hex_03.Thm_Formalism_MainNotions_WeightDegreeSizes_core_top
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution : OrthoNormBoundUniform := by
  classical
  intro C1 C2 C3
  refine ⟨|C1| * |C3| + |C2|, fun D L hL h1 h2 h3 u => ?_⟩
  have hx : 0 < L.sc.x := lt_trans zero_lt_one L.sc.one_lt_alt
  have hTpos : (0 : ℝ) < ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.pos
  have hlT0 : 0 ≤ Real.log ((D.mem u).A.T : ℝ) := Real.log_natCast_nonneg _
  have hLpos : 0 ≤ L.sc.L := by unfold Scale.L; exact (Real.rpow_pos_of_pos hx _).le
  have hLa : 0 ≤ L.La := le_trans hLpos hL
  have hb' : 0 ≤ L.sc.b' := by
    unfold Scale.b' Scale.a Scale.b Scale.X'; positivity
  have hmN : (D.R.m : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
    have : D.R.m ≤ D.R.N D.R.m := by
      unfold Ranks.N
      nlinarith [Nat.zero_le D.R.k, Nat.zero_le (D.R.m * D.R.t)]
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := Nat.cast_nonneg _
  have hS0 : 0 ≤ L.Sc + (D.R.m : ℝ) * L.etaSz :=
    add_nonneg L.Sc_pos.le (mul_nonneg hm0 L.etaSz_pos.le)
  have hlT : Real.log ((D.mem u).A.T : ℝ) ≤ |C3| * ((D.R.N D.R.m : ℝ) * L.La) := by
    have e1 := h3 u
    have e2 : C3 * ((D.R.m : ℝ) * L.sc.L) ≤ |C3| * ((D.R.m : ℝ) * L.sc.L) :=
      mul_le_mul_of_nonneg_right (le_abs_self C3) (mul_nonneg hm0 hLpos)
    have e3 : (D.R.m : ℝ) * L.sc.L ≤ (D.R.N D.R.m : ℝ) * L.La := mul_le_mul hmN hL hLpos hN0
    have e4 := mul_le_mul_of_nonneg_left e3 (abs_nonneg C3)
    linarith
  let g : D.what₂.Tau → ℝ := fun τ => -((D.fm u).deg τ : ℝ) * Real.log ((D.mem u).A.T : ℝ) +
    C2 * ((D.R.N D.R.m : ℝ) * D1 D L τ + (D.R.N D.R.m : ℝ) ^ 2) * L.La
  have hfac : ∀ τ, ((D.mem u).A.T : ℝ) ^ (-((D.fm u).deg τ)) * (D.fm u).beOn τ ^ 2 ≤ Real.exp (g τ) := by
    intro τ
    have e : ((D.mem u).A.T : ℝ) ^ (-((D.fm u).deg τ)) =
        Real.exp (-((D.fm u).deg τ : ℝ) * Real.log ((D.mem u).A.T : ℝ)) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hTpos]
      congr 1
      push_cast
      ring
    show _ ≤ Real.exp (_ + _)
    rw [Real.exp_add, e]
    exact mul_le_mul_of_nonneg_left (h2 u τ) (Real.exp_pos _).le
  let P : ℝ := (|C1| * |C3| + |C2|) * ((L.Sc + (D.R.m : ℝ) * L.etaSz) * (D.R.N D.R.m : ℝ) + (D.R.N D.R.m : ℝ) ^ 2) * L.La
  have hnt : ∀ τ, NotTop D τ → g τ - P ≤ 0 := by
    intro τ hn
    have := core_nontop (C2 := C2) (C3 := C3) ((h1 u τ).2 hn) hS0 hN0 hLa hlT0 hlT
    show -((D.fm u).deg τ : ℝ) * _ + C2 * (_ * D1 D L τ + _) * _ - P ≤ 0
    unfold D1
    rw [if_pos hn, add_zero]
    linarith
  have htp : ∀ t : D.host.TT, g (tauOfTop D t) - P ≤
      -((L.aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ)) +
        (|C1| * |C3| + |C2|) * (L.sc.b' * (D.R.N D.R.m : ℝ)) * L.La := by
    intro t
    have ht := isTopAt_tauOfTop D t
    have h0 := (h1 u (tauOfTop D t)).1 t ht
    have h0' : |((D.fm u).deg (tauOfTop D t) : ℝ) - (L.aT t : ℝ)| ≤
        C1 * (L.sc.b' + (L.Sc + (D.R.m : ℝ) * L.etaSz) + (D.R.N D.R.m : ℝ)) := by
      rw [← add_assoc]; exact h0
    have := core_top (C2 := C2) (C3 := C3) h0' hS0 hb' hN0 hLa hlT0 hlT
    show -((D.fm u).deg (tauOfTop D t) : ℝ) * _ + C2 * (_ * D1 D L (tauOfTop D t) + _) * _ - P ≤ _
    unfold D1
    rw [if_neg (not_notTop ht)]
    linarith
  have hsum : ∑ τ, g τ ≤ SZbP D L (|C1| * |C3| + |C2|) u := by
    have s1 : ∑ τ, g τ = ∑ τ, (g τ - P) + (D.R.f : ℝ) * P := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul]
      ring
    have s2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ => ¬ NotTop D τ) (fun τ => g τ - P)
    have s3 : ∑ τ ∈ Finset.univ.filter (fun τ => ¬ ¬ NotTop D τ), (g τ - P) ≤ 0 :=
      Finset.sum_nonpos fun τ hτ => hnt τ (not_not.mp (Finset.mem_filter.mp hτ).2)
    have s4 := sum_top D (fun τ => g τ - P)
    have s5 := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset D.host.TT)) => htp t)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Finset.sum_neg_distrib] at s5
    unfold SZbP
    have : (D.R.f : ℝ) * P + (D.host.TT.card : ℝ) * ((|C1| * |C3| + |C2|) * (L.sc.b' * (D.R.N D.R.m : ℝ)) * L.La) =
        (|C1| * |C3| + |C2|) * ((D.host.TT.card : ℝ) * L.sc.b' * (D.R.N D.R.m : ℝ) +
          (D.R.f : ℝ) * ((D.R.m : ℝ) * L.etaSz + L.Sc) * (D.R.N D.R.m : ℝ) +
          (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2) * L.La := by
      show (D.R.f : ℝ) * ((|C1| * |C3| + |C2|) * ((L.Sc + (D.R.m : ℝ) * L.etaSz) * (D.R.N D.R.m : ℝ) + (D.R.N D.R.m : ℝ) ^ 2) * L.La) + _ = _
      ring
    linarith
  unfold Formalism.MainNotions.product_first_zeroth_parts.ptB
  calc ∏ τ, ((D.mem u).A.T : ℝ) ^ (-((D.fm u).deg τ)) * (D.fm u).beOn τ ^ 2
      ≤ ∏ τ, Real.exp (g τ) :=
        Finset.prod_le_prod (fun τ _ => mul_nonneg (zpow_nonneg hTpos.le _) (sq_nonneg _)) (fun τ _ => hfac τ)
    _ = Real.exp (∑ τ, g τ) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 hsum
end Formalism.MainNotions.WeightDegreeSizes
