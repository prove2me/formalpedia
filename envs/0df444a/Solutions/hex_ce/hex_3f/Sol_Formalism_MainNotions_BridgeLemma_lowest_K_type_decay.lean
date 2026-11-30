-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lowest_K_type_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:16:37.063819+00:00
-- url     : https://prove2.me/submissions/00a77a6b-31f4-44f2-bd52-009a8e920a8d

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_3f.hex_d1.Thm_Formalism_MainNotions_BridgeLemma_L1_hs_exp_le
import Theorems.hex_8b.hex_7b.Thm_Formalism_MainNotions_BridgeLemma_L1_exists_sign
import Theorems.hex_a0.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_L1_card_SgIx_le
import Theorems.hex_19.hex_30.Thm_Formalism_MainNotions_BridgeLemma_coef_le_compressed_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_53.Thm_Formalism_REAL_hermitian_small_ball
import Theorems.hex_d9.hex_fe.Thm_Formalism_REAL_polar_decomposition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open L1
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hDec : DiscreteSeriesDecayBound D) {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ}
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) {E : H →L[ℂ] H}
    (hE : IsOrthProjOnto E (lowKSub ε lam σ)) {w : H} (hw : IsLowUnit ε lam σ w) {h : ℝ}
    (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (hh : 120 * (n : ℝ) * ((min (pOf ε) (qOf ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h)
    (hpos : 1 ≤ min (pOf ε) (qOf ε)) (g : UJ ε) (hg : (n : ℝ) * Real.exp 2 + 1 < hsG g) :
    ∃ t : ℝ, hsG g ≤ n * Real.exp (2 * t) ∧
      ‖coefOn σ w w g‖ ≤ Real.exp (-(h / 8 / Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ)) * t)) := by
  obtain ⟨s, hcs⟩ := exists_sign ε
  set q0 : ℕ := min (pOf ε) (qOf ε) with hq0
  have hn1 : 1 ≤ n := le_trans hpos (hcs ▸ card_SgIx_le ε s)
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  obtain ⟨k, X, hk, hX, hgk⟩ := (polar_decomposition_holds n ε).1 (umat g) g.2
  have hsg : hs (umat g) ≤ n * Real.exp (2 * Real.sqrt (hs X)) := by
    rw [hgk, ((hermitian_small_ball n ε).2 (NormedSpace.exp X) k hk).2]
    exact hs_exp_le X
  refine ⟨Real.sqrt (hs X), hsg, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have ht1 : 1 ≤ Real.sqrt (hs X) := by
    have h7 : (n : ℝ) * Real.exp 2 < n * Real.exp (2 * Real.sqrt (hs X)) := by
      have : (n : ℝ) * Real.exp 2 + 1 < hs (umat g) := hg
      linarith
    have h8 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left h7 hn0.le)
    linarith
  have hX0 : 0 ≤ hs X := by unfold hs; positivity
  have hd := hDec n ε lam hlam H σ hσ E hE h hgap hh k X hk hX
  have hq1 : (1 : ℝ) ≤ Real.sqrt (2 * (q0 : ℝ)) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ q0 := by exact_mod_cast hpos
    linarith
  have hmin : Real.sqrt (hs X) / Real.sqrt (2 * (q0 : ℝ)) ≤
      min (hs X) (Real.sqrt (hs X) / Real.sqrt (2 * (q0 : ℝ))) := by
    refine le_min ?_ le_rfl
    calc Real.sqrt (hs X) / Real.sqrt (2 * (q0 : ℝ)) ≤ Real.sqrt (hs X) :=
          div_le_self (Real.sqrt_nonneg _) hq1
      _ ≤ Real.sqrt (hs X) * Real.sqrt (hs X) := le_mul_of_one_le_left (Real.sqrt_nonneg _) ht1
      _ = hs X := Real.mul_self_sqrt hX0
  have hc : ‖coefOn σ w w g‖ ≤ ‖E.comp ((σ (k * NormedSpace.exp X)).comp E)‖ := by
    show ‖⟪w, σ (umat g) w⟫_ℂ‖ ≤ _
    rw [hgk]
    exact coef_le_compressed_norm hE hw.2 hw.1
  refine hc.trans (hd.trans ?_)
  unfold decBound
  rw [Real.exp_le_exp]
  have h9 : h / 8 * (Real.sqrt (hs X) / Real.sqrt (2 * (q0 : ℝ))) ≤
      h / 8 * min (hs X) (Real.sqrt (hs X) / Real.sqrt (2 * (q0 : ℝ))) :=
    mul_le_mul_of_nonneg_left hmin (by positivity)
  have e9 : h / 8 / Real.sqrt (2 * (q0 : ℝ)) * Real.sqrt (hs X) =
      h / 8 * (Real.sqrt (hs X) / Real.sqrt (2 * (q0 : ℝ))) := by ring
  rw [e9]
  linarith
end Formalism.MainNotions.BridgeLemma
