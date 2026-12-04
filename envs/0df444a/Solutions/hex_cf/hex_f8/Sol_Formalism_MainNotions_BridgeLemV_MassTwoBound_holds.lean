-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemV.MassTwoBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:09.698311+00:00
-- url     : https://prove2.me/submissions/71bc0cca-f029-4cea-8fd6-8552ccfa141c

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Theorems.hex_c1.hex_92.Thm_Formalism_MainNotions_BridgeLemV_std_form_eq
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_BridgeLemV_std_lattice_eq
import Theorems.hex_bb.hex_fc.Thm_Formalism_MainNotions_BridgeLemV_mass_two_eq
import Theorems.hex_42.hex_cd.Thm_Formalism_MainNotions_BridgeLemV_classNumber_le
import Theorems.hex_39.hex_59.Thm_Formalism_HermitianLattices_Ext_L3_finrank_eq_two_fDeg
import Theorems.hex_91.hex_12.Thm_Formalism_HermitianLattices_Ext_L3_massRatio_pos
import Theorems.hex_66.hex_23.Thm_Formalism_HermitianLattices_Ext_L3_vInv_pos
import Theorems.hex_8c.hex_41.Thm_Formalism_MainNotions_BridgeLemVL_mass_ratio_rank_two_le
import Theorems.hex_c8.hex_69.Thm_Formalism_MainNotions_BridgeLemVL_zeta_two_eq_pi_sq_div_six
import Theorems.hex_05.hex_e0.Thm_Formalism_MainNotions_BridgeLemVN_mass_std_one_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions.BridgeLemV
theorem _root_.solution : MassTwoBound := by
  intro E _ _ _ hE
  rw [mass_two_eq hE]
  have h1 : mass (Formalism.MainNotions.StandardLattice.stdForm E 1) (Formalism.MainNotions.StandardLattice.stdLat E 1) ≤
      ((classNumber E * 2 ^ fDeg E : ℕ) : ℝ) := by
    rw [std_form_eq, std_lattice_eq]; exact Formalism.MainNotions.BridgeLemVN.mass_std_one_le hE
  have hc := classNumber_le hE
  have hv0 : 0 ≤ vInv E := (vInv_pos E).le
  have hA0 : 0 ≤ (2 * vInv E) ^ fDeg E * (1 + (fDeg E : ℝ) * Real.log (2 * vInv E)) ^ (2 * fDeg E) :=
    le_trans (Nat.cast_nonneg _) hc
  have hA : mass (Formalism.MainNotions.StandardLattice.stdForm E 1) (Formalism.MainNotions.StandardLattice.stdLat E 1) ≤
      (2 * vInv E) ^ fDeg E * (1 + (fDeg E : ℝ) * Real.log (2 * vInv E)) ^ (2 * fDeg E) * 2 ^ fDeg E := by
    refine h1.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hZ : Real.exp (2 * ((Module.finrank ℚ E : ℝ) * Formalism.MainNotions.BridgeLemVL.Z2)) =
      Real.exp (2 * Real.pi ^ 2 * fDeg E / 3) := by
    rw [Formalism.MainNotions.BridgeLemVL.zeta_two_eq_pi_sq_div_six, finrank_eq_two_fDeg hE]
    congr 1
    push_cast
    ring
  have hB := (Formalism.MainNotions.BridgeLemVL.mass_ratio_rank_two_le hE).trans (le_of_eq (by rw [hZ]))
  calc mass (Formalism.MainNotions.StandardLattice.stdForm E 1) (Formalism.MainNotions.StandardLattice.stdLat E 1) * massRatioRightSide E 2
      ≤ ((2 * vInv E) ^ fDeg E * (1 + (fDeg E : ℝ) * Real.log (2 * vInv E)) ^ (2 * fDeg E) * 2 ^ fDeg E) *
          (((vInv E / Real.pi) ^ 2) ^ fDeg E * Real.exp (2 * Real.pi ^ 2 * fDeg E / 3)) :=
        mul_le_mul hA hB (massRatio_pos hE 2 le_rfl).le (by positivity)
    _ = boundTwo E := by unfold boundTwo; ring
end Formalism.MainNotions.BridgeLemV
