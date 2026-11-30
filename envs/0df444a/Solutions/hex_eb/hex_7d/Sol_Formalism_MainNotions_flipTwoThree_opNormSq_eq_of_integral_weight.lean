-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.opNormSq_eq_of_integral_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:18.911567+00:00
-- url     : https://prove2.me/submissions/e9d38065-703e-4e41-a5dd-13b0b1dc5f0a

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_13.hex_4e.Thm_Formalism_MainNotions_flipTwoThree_Th_tied
import Theorems.hex_50.hex_8b.Thm_Formalism_MainNotions_flipTwoThree_jet_sq_le
import Theorems.hex_83.hex_14.Thm_Formalism_MainNotions_flipTwoThree_jet_bd
import Theorems.hex_f1.hex_10.Thm_Formalism_MainNotions_flipTwoThree_le_sq_of_le_sqrt_mul
import Theorems.hex_b3.hex_84.Thm_Formalism_MainNotions_flipTwoThree_supB_nonneg
import Theorems.hex_31.hex_d6.Thm_Formalism_MainNotions_flipTwoThree_jetF_nonneg
import Theorems.hex_e7.hex_48.Thm_Formalism_MainNotions_flipTwoThree_prod_om_pow_pos
import Theorems.hex_47.hex_eb.Thm_Formalism_BasicNotions_opNormAt_sq_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (X : KerData D u) (hCM : X.ConjMetric) (hG : AdmittedGaloisConjugateKernels X) (Cd : ℝ)
    (h5 : adm5 X Cd) (hS : ThetaSupremumBound D) (hJ : JetInt D) (hv : 0 ≤ D.host.v) (i : ℕ) (hi : i < D.R.m)
    (hth : ∀ s L L', (D.fm u).thFree i s L L' = thetaLocalFactorAtIndex D u i s) (hK : (D.fm u).KRat i)
    (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ) (hn : ∀ τ, ((n τ : ℕ) : ℚ) = absQ (nuLift D u τ i)) :
    opSq D ((D.fm u).lat i) ((D.fm u).lat (i + 1)) s ((D.fm u).KL i hK) ≤
      (Fintype.card ((D.mem u).C.cls (i + 1)) : ℝ) * ((Fintype.card ((D.mem u).C.cls i) : ℝ) * blockB D u Cd i s n) := by
  have hM0 : 0 ≤ blockB D u Cd i s n := by
    unfold blockB
    have := supB_nonneg D u Cd i s hv
    have := jetF_nonneg D i n
    have := (prod_om_pow_pos D s n).le
    positivity
  set M := blockB D u Cd i s n with hM
  refine opNormAt_sq_le _ _ _ _ ((D.fm u).lat_good i).1 (InfinitePlace.mk s)
    (IsTotallyComplex.isComplex _) ((D.fm u).KL i hK) _ (by positivity) (fun x => ?_)
  rw [hCM.2.2 (i + 1) (by omega) s _, hCM.2.2 i hi.le s x]
  set y := (D.fm u).KL i hK x with hy
  have ha0 : ∀ c, 0 ≤ X.nrm i s c x := fun c => hCM.2.1 i hi.le s c x
  have ha'0 : ∀ c, 0 ≤ X.nrm (i + 1) s c y := fun c => hCM.2.1 (i + 1) (by omega) s c y
  have hw0 : ∀ c, 0 ≤ ((Nat.card ((D.mem u).C.stab i c) : ℝ))⁻¹ := fun c => by positivity
  have hw1 : ∀ c, ((Nat.card ((D.mem u).C.stab i c) : ℝ))⁻¹ ≤ 1 := fun c => Nat.cast_inv_le_one _
  have hw'0 : ∀ c, 0 ≤ ((Nat.card ((D.mem u).C.stab (i + 1) c) : ℝ))⁻¹ := fun c => by positivity
  have hw'1 : ∀ c, ((Nat.card ((D.mem u).C.stab (i + 1) c) : ℝ))⁻¹ ≤ 1 := fun c => Nat.cast_inv_le_one _
  set Sx := ∑ c, ((Nat.card ((D.mem u).C.stab i c) : ℝ))⁻¹ * X.nrm i s c x with hSx
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun c _ => mul_nonneg (hw0 c) (ha0 c)
  obtain ⟨hker, hQ⟩ := hG s i hi hK x y
  have hjet : ∀ L L', ‖jet (X.cf i s L L') (X.Q i s L L' x y)‖ ≤
      Real.sqrt M * (Real.sqrt (X.nrm i s L x) * Real.sqrt (X.nrm (i + 1) s L' y)) := by
    intro L L'
    obtain ⟨hdeg, hfock⟩ := hQ L L'
    have hb := jet_bd D hJ i s (X.Th i s L L') (X.cf i s L L') (supB D u Cd i s) (X.cf_sum i hi s L L')
      (fun z => Th_tied D u X Cd h5 hS i hi s L L' (hth s L L') z) n (X.Q i s L L' x y).support
      (fun e he τ => by
        have := hdeg e he τ
        rw [← hn τ] at this
        exact_mod_cast this)
    unfold jetN at hb
    have hJs : (∑ e ∈ (X.Q i s L L' x y).support, (e.prod fun _ k => (k.factorial : ℝ)) * ‖X.cf i s L L' e‖ ^ 2) ≤
        supB D u Cd i s * jetF D i n * (∏ τ, D.gx.Om τ s ^ n τ)⁻¹ := by
      rwa [le_mul_inv_iff₀ (prod_om_pow_pos D s n)]
    have hJ0 : 0 ≤ supB D u Cd i s * jetF D i n * (∏ τ, D.gx.Om τ s ^ n τ)⁻¹ := by
      have := supB_nonneg D u Cd i s hv
      have := jetF_nonneg D i n
      have := (prod_om_pow_pos D s n).le
      positivity
    have hf0 : 0 ≤ fockSq (X.Q i s L L' x y) := by
      unfold fockSq
      refine Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) ?_
      exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have haa : 0 ≤ X.nrm i s L x * X.nrm (i + 1) s L' y := mul_nonneg (ha0 L) (ha'0 L')
    have hf1 : fockSq (X.Q i s L L' x y) ≤
        max (∏ τ, hook (nuLift D u τ i)) 0 * (X.nrm i s L x * X.nrm (i + 1) s L' y) := by
      refine le_trans hfock ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) haa
    have hsq : ‖jet (X.cf i s L L') (X.Q i s L L' x y)‖ ^ 2 ≤ M * (X.nrm i s L x * X.nrm (i + 1) s L' y) := by
      refine le_trans (jet_sq_le _ _) (le_trans (mul_le_mul hf1 hJs ?_ ?_) (le_of_eq ?_))
      · refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (by positivity)
        exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      · exact mul_nonneg (le_max_right _ _) haa
      · rw [hM]; unfold blockB; ring
    have := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul hM0, Real.sqrt_mul (ha0 L)] at this
  have per : ∀ L', X.nrm (i + 1) s L' y ≤ (Fintype.card ((D.mem u).C.cls i) : ℝ) * M * Sx := by
    intro L'
    set r := Real.sqrt M * ∑ L, ((Nat.card ((D.mem u).C.stab i L) : ℝ))⁻¹ * Real.sqrt (X.nrm i s L x) with hr
    have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun c _ => mul_nonneg (hw0 c) (Real.sqrt_nonneg _))
    have h1 : X.nrm (i + 1) s L' y ≤ Real.sqrt (X.nrm (i + 1) s L' y) * r := by
      have e1 : X.nrm (i + 1) s L' y =
          (∑ L, ((Nat.card ((D.mem u).C.stab i L) : ℂ))⁻¹ * jet (X.cf i s L L') (X.Q i s L L' x y)).re := by
        rw [← hker L']; rfl
      refine le_trans (le_of_eq e1) (le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) ?_))
      rw [hr, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun L _ => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc ((Nat.card ((D.mem u).C.stab i L) : ℝ))⁻¹ * ‖jet (X.cf i s L L') (X.Q i s L L' x y)‖
          ≤ ((Nat.card ((D.mem u).C.stab i L) : ℝ))⁻¹ *
            (Real.sqrt M * (Real.sqrt (X.nrm i s L x) * Real.sqrt (X.nrm (i + 1) s L' y))) :=
            mul_le_mul_of_nonneg_left (hjet L L') (hw0 L)
        _ = _ := by ring
    have h2 := le_sq_of_le_sqrt_mul (ha'0 L') hr0 h1
    refine le_trans h2 ?_
    rw [hr, mul_pow, Real.sq_sqrt hM0]
    have h3 : (∑ L, ((Nat.card ((D.mem u).C.stab i L) : ℝ))⁻¹ * Real.sqrt (X.nrm i s L x)) ^ 2 ≤
        (Fintype.card ((D.mem u).C.cls i) : ℝ) * Sx := by
      refine le_trans sq_sum_le_card_mul_sum_sq ?_
      rw [Finset.card_univ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt (ha0 L), sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hw0 L) (hw1 L)) (ha0 L)
    calc M * _ ≤ M * ((Fintype.card ((D.mem u).C.cls i) : ℝ) * Sx) := mul_le_mul_of_nonneg_left h3 hM0
      _ = _ := by ring
  calc ∑ c, ((Nat.card ((D.mem u).C.stab (i + 1) c) : ℝ))⁻¹ * X.nrm (i + 1) s c y
      ≤ ∑ _c : (D.mem u).C.cls (i + 1), (Fintype.card ((D.mem u).C.cls i) : ℝ) * M * Sx :=
        Finset.sum_le_sum fun c _ => le_trans (mul_le_of_le_one_left (ha'0 c) (hw'1 c)) (per c)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end Formalism.MainNotions.flipTwoThree
