-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_conclusion_of_row_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:28.635153+00:00
-- url     : https://prove2.me/submissions/66bfad1c-ea8d-4a27-8f40-1b4b11b59ed2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_96.hex_12.Thm_Formalism_MainNotions_BridgeLemma_xiHyp_of_stX
import Theorems.hex_d6.hex_1c.Thm_Formalism_MainNotions_BridgeLemma_row_bound_of_rows_hypotheses
import Theorems.hex_ad.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_ev_kLow
import Theorems.hex_29.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_ev_k
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hCl : 1 ≤ sCl Fm)
    (h8 : ∀ Cg cb Cu cT CT C0 A : ℝ, VanishingOnXAndXPlus.admF8 Fm Cg cb Cu cT CT C0 A)
    (h16 : ∀ Cg cb Cu cT CT C0 A : ℝ, VanishingOnXAndXPlus.FamilySixteenthHypothesis Fm Cg cb Cu cT CT C0 A)
    (hR : RowsF Fm C1 X Y) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 3) : VanishingOnXAndXPlus.OrbitValuationBound Fm c := by
  refine ⟨hc0, fun Cg cb Cu cT CT C0 A => ?_⟩
  obtain ⟨x8, H8⟩ := h8 Cg cb Cu cT CT C0 A
  obtain ⟨CX, cX, x16, CyclotomicCharacterContinuous⟩ := h16 Cg cb Cu cT CT C0 A
  obtain ⟨C₀, HR⟩ := hR Cg cb Cu cT CT C0 A
  set C : ℝ := max (max C₀ 1) (max (max CT Fm.CGam) (|CX| * max 1 |cX|)) with hCdef
  have c1 : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have c2 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have c3 : CT ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have c4 : Fm.CGam ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have c5 : |CX| * max 1 |cX| ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨xR, HRr⟩ := HR C c1
  obtain ⟨K₀, HB⟩ := row_bound_of_rows_hypotheses C c2
  obtain ⟨xm, _, Hm⟩ := ev_m Fm 4
  obtain ⟨xk, _, Hk⟩ := ev_k Fm (max 3 (6 * Real.log (3 * C0)))
  obtain ⟨xl, _, Hl⟩ := ev_kLow Fm K₀
  refine ownEv_intro Fm (max (max x8 x16) (max (max xR xm) (max xk xl))) fun x hx hx1 i u u' => ?_
  have g8 : x8 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have g16 : x16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have gR : xR ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have gm : xm ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have gk : xk ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have gl : xl ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  intro hH
  have hm4 : 4 ≤ (Fm.D x i).R.m := by exact_mod_cast Hm x gm i
  have hk := Hk x gk i
  have hk3 : (3 : ℝ) ≤ (Fm.D x i).R.k := le_trans (le_max_left _ _) hk
  have hlog : 1 ≤ Real.log ((Fm.D x i).R.k : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hf1 : (1 : ℝ) ≤ (Fm.D x i).R.f := by
    have : 1 ≤ (Fm.D x i).R.f := by
      have h1 : (Fm.D x i).R.f = 2 * (Fm.D x i).R.ord := rfl
      have := (Fm.D x i).R.ord_pos
      omega
    exact_mod_cast this
  have hx6 : 6 * Real.log (3 * C0) ≤ ((Fm.D x i).R.k : ℝ) * (Fm.D x i).R.f * Real.log (Fm.D x i).R.k := by
    have h1 : 6 * Real.log (3 * C0) ≤ ((Fm.D x i).R.k : ℝ) := le_trans (le_max_right _ _) hk
    have h2 : ((Fm.D x i).R.k : ℝ) ≤ ((Fm.D x i).R.k : ℝ) * (Fm.D x i).R.f := le_mul_of_one_le_right (by linarith) hf1
    have h3 : ((Fm.D x i).R.k : ℝ) * (Fm.D x i).R.f ≤
        ((Fm.D x i).R.k : ℝ) * (Fm.D x i).R.f * Real.log (Fm.D x i).R.k :=
      le_mul_of_one_le_right (by positivity) hlog
    linarith
  obtain ⟨r1, r2, r3⟩ := HRr x gR i hx1 u u' hH
  exact HB (X x hx1 i) (Y x hx1 i u u') hH hm4 hCl c3 (by rw [Fm.CGam_eq]; exact c4) (Hl x gl i) hx6
    ((H8 x g8 i u u') hH) (xiHyp_of_stX _ _ hH (CyclotomicCharacterContinuous x g16 i u u') c5 c2) r1 r2 r3 c hc
end Formalism.MainNotions.BridgeLemma
