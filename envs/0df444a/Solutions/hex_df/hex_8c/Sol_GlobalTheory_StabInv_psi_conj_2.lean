-- Prove2me | solution 2 for GlobalTheory.StabInv.psi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:22.30401+00:00
-- url     : https://prove2.me/submissions/28cbbcd7-628e-4e67-bc4f-27db6b78e54e

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UMatMulLoc
import Theorems.hex_c6.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBG_psi_mul_nset
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3a.hex_83.Thm_Formalism_QuantumDeterminants_unipotent_subgroup_holds
import Theorems.hex_52.hex_01.Thm_PI_AmpRootCommon_uh_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StabInv
open Formalism.QuantumDeterminants PI.AmpRootCommon PI.AmpRelAtPt
variable {k r : ℕ}
namespace GlobalTheory.StabInv
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (c : ℂ) {n m : MatKR k r}
    (hn : n ∈ Nset k r) (hm : m ∈ Nset k r) : psi k r z c (n⁻¹ * m * n) = psi k r z c m := by
  obtain ⟨hone, hmulN, hinvN⟩ := Formalism.QuantumDeterminants.unipotent_subgroup_holds k r
  have hni : n⁻¹ ∈ Nset k r := hinvN n hn
  have h1 : psi k r z c 1 = 1 := by
    have hmul := Formalism.FourierDecayAlt.P.PBG.psi_mul_nset z hz c hone hone
    rw [Matrix.one_mul] at hmul
    have hne : psi k r z c 1 ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hne (hmul.symm.trans (mul_one _).symm)
  have hinv : n⁻¹ * n = 1 := uh_inv_mul hn.1
  have hpair := Formalism.FourierDecayAlt.P.PBG.psi_mul_nset z hz c hni hn
  rw [hinv, h1] at hpair
  rw [Formalism.FourierDecayAlt.P.PBG.psi_mul_nset z hz c (hmulN _ hni _ hm) hn,
    Formalism.FourierDecayAlt.P.PBG.psi_mul_nset z hz c hni hm]
  calc psi k r z c n⁻¹ * psi k r z c m * psi k r z c n
      = psi k r z c m * (psi k r z c n⁻¹ * psi k r z c n) := by ring
    _ = psi k r z c m := by rw [← hpair, mul_one]
end GlobalTheory.StabInv
