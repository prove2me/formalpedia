-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.term_points_setup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:38.885835+00:00
-- url     : https://prove2.me/submissions/666f347d-17c5-429a-9561-2124a14936bd

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_5e.hex_3d.Thm_Formalism_MainNotions_BridgeLemma_window_radius_pos
import Theorems.hex_d5.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_prod_minor_max_le_height_size
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_55.hex_a2.Thm_Formalism_QuantumDeterminants_gNonneg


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable (D : D7) (large₂ : SizeData₂ D)
variable {D}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : ℝ) (hH : 1 ≤ H) {w w' : D.what₂.Word}
    {zs zs' : D.what₂.Tau → Fin (2 * D.R.rS + D.R.k + 1) → ℂ} {γs : D.what₂.Tau → MatKR D.R.k D.R.rS}
    {ps : D.what₂.Tau → Point ℂ (D.R.rS + 1)} (h : TermPts D w w' zs zs' γs ps) (τ₀ : D.what₂.Tau) :
    (∀ τ, 0 < Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ)) ∧
    ∏ τ, max 1 (Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ)) ≤
      (H ^ D.R.f * ∏ τ, sizeV H (zs τ) (zs' τ) (γs τ)) ^ 2 ∧
    (∀ l ∈ ptBlockEnds (ps τ₀), ∀ τ, 0 < ‖DminN (zs τ) (zs' τ) (γs τ) l‖) ∧
    (∀ l ∈ ptBlockEnds (ps τ₀), 1 ≤ ∏ τ, ‖DminN (zs τ) (zs' τ) (γs τ) l‖) := by
  obtain ⟨h1, _, _, h4⟩ := h
  have hG : ∀ τ, 0 < Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ) := by
    intro τ
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1 τ
    have := Formalism.QuantumDeterminants.gNonneg D.R.k D.R.rS (zs τ) (zs' τ) a1 a2 (by rw [a3]; exact window_radius_pos D w)
      (by rw [a4]; exact window_radius_pos D w') (γs τ) a5.1
    exact lt_of_le_of_ne this (Ne.symm a5.2.2)
  refine ⟨hG, ?_, ?_, ?_⟩
  · have hle : ∀ τ, max 1 (Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ)) ≤
        (max 1 ‖DminN (zs τ) (zs' τ) (γs τ) (D.R.rS + 1)‖) ^ 2 := by
      intro τ
      obtain ⟨a1, a2, a3, a4, a5⟩ := h1 τ
      have e : DminN (zs τ) (zs' τ) (γs τ) (D.R.rS + 1) =
          Dmin D.R.k D.R.rS (zs τ) (zs' τ) (γs τ) (Fin.last (D.R.rS + 1)) := by
        unfold DminN
        rw [dif_pos (by omega)]
        rfl
      have g1 : Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ) ≤ ‖DminN (zs τ) (zs' τ) (γs τ) (D.R.rS + 1)‖ ^ 2 := by
        rw [e, ← Complex.normSq_eq_norm_sq]
        unfold Gf
        have : 0 ≤ Tz D.R.k D.R.rS (zs τ) * Tz D.R.k D.R.rS (zs' τ) *
            Complex.normSq (Dmin D.R.k D.R.rS (zs τ) (zs' τ) (γs τ) ⟨D.R.rS, by omega⟩) := by
          rw [a3, a4]
          exact mul_nonneg (mul_nonneg (window_radius_pos D w).le (window_radius_pos D w').le) (Complex.normSq_nonneg _)
        linarith
      have m1 : (1 : ℝ) ≤ max 1 ‖DminN (zs τ) (zs' τ) (γs τ) (D.R.rS + 1)‖ := le_max_left _ _
      have m2 : ‖DminN (zs τ) (zs' τ) (γs τ) (D.R.rS + 1)‖ ≤ max 1 ‖DminN (zs τ) (zs' τ) (γs τ) (D.R.rS + 1)‖ :=
        le_max_right _ _
      refine max_le (by nlinarith) (le_trans g1 (pow_le_pow_left₀ (norm_nonneg _) m2 2))
    refine le_trans (Finset.prod_le_prod (fun _ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => hle τ)) ?_
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (le_max_left _ _)))
      (prod_minor_max_le_height_size H hH zs zs' γs _) 2
  · intro l hl τ
    have hp := h4 τ₀ l hl
    rcases (norm_nonneg (DminN (zs τ) (zs' τ) (γs τ) l)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (by rw [← h0]; norm_num)] at hp
      linarith
  · intro l hl
    have hp := h4 τ₀ l hl
    rw [Finset.prod_pow] at hp
    have h0 : 0 ≤ ∏ τ, ‖DminN (zs τ) (zs' τ) (γs τ) l‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith
end Formalism.MainNotions.BridgeLemma
