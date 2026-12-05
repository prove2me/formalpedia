-- Prove2me | solution 1 for GlobalTheory.TypeAsm.FramePf.herm_smul_l
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:44:39.577337+00:00
-- url     : https://prove2.me/submissions/1b0f977c-7409-4644-8917-de5548330184

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_d8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotentStatement
import Definitions.hex_bc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealMatrixMemBesselUnipotentOfFrameStatement
import Definitions.hex_44.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelLinearMapMatrixExistsStatement
import Definitions.hex_e4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelHyperbolicBasisScaledStatement
import Definitions.hex_7d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualVectorsNormalFormMemSecondFlagStatement
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockAntidiagonalScaledPairingMatrixStatement
import Definitions.hex_92.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormGivesRealNormalForm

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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FramePf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) (α : ℂ) :
    Formalism.QuantumDeterminants.herm H (α • v) w = α * Formalism.QuantumDeterminants.herm H v w := by
  simp [Formalism.QuantumDeterminants.herm, Matrix.mulVec_smul, dotProduct_smul]
