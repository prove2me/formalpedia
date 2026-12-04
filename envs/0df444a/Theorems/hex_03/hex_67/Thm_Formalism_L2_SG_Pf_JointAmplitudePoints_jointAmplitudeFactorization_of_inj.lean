-- Prove2me | Theorems.hex_03.hex_67.Thm_Formalism_L2_SG_Pf_JointAmplitudePoints_jointAmplitudeFactorization_of_inj
-- name    : Formalism.L2.SG.Pf.JointAmplitudePoints.jointAmplitudeFactorization_of_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:29:57.423998+00:00
-- url     : https://prove2.me/theorems/0367213c-7dee-5746-b8f8-be4a5f352c99
-- title:
--   Joint Amplitude Points: joint Amplitude Factorization of inj
-- statement:
--   The Joint Amplitude Points construction uses the joint Amplitude Factorization of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/JointAmplitudePoints.lean#L99-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/JointAmplitudePoints.lean#L99-L160

import Mathlib
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_5e.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_JointAmplitudePoints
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
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.JointAmplitudePoints
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem Formalism.L2.SG.Pf.JointAmplitudePoints.jointAmplitudeFactorization_of_inj (Y : Full X) (u u' : D.what₂.Word) (large₂ : SizeData₂ D) (C1 : ℝ) {θ : ℝ} (C : Choice X θ)
    (hB : WuBessel C) (ν νL : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : Formalism.FourierDecayAlt.PN.Pts D.host.E D.R.rS → ℝ)
    (hinj : ∀ w w' : Point D.host.E (D.R.rS + 1), toPts w = toPts w' → w = w')
    (hR : RelPtExP u u' C) (hM : RMeasExP u u' C) (hP : LocalAmplitudesPositive Y u u' ν C hB) (hT : ThetaWinP Y u u' ν C hB large₂ C1) :
    Formalism.L2.SG.Pf.BDat.JointAmplitudeFactorization (Y.tO u u') (NOf2 Y u u' νL ν ng) large₂ C1 (Formalism.L2.SG.Pf.BDat.WX C u u')
      (Formalism.L2.SG.Pf.BDat.AX hB u u') (D.mem u).A.T (D.mem u').A.T 1 := by sorry
