-- Prove2me | Theorems.hex_0a.hex_81.Thm_GlobalTheory_ThetaSignLat_host_facts
-- name    : GlobalTheory.ThetaSignLat.host_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:44:13.980814+00:00
-- url     : https://prove2.me/theorems/0a814261-2c97-5741-9f1b-dd1ef0bb3127
-- title:
--   Theta Sign Lat: host facts
-- statement:
--   The Theta Sign Lat construction uses the host facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePointSignEqThetaLawSemicharacter.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePointSignEqThetaLawSemicharacter.lean#L54-L76

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeSemicharacterVacuumStatement
import Definitions.hex_14.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharFiniteAdeleRationalEqExpTraceStatement
import Definitions.hex_b4.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStarStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHomHermitianTraceFormSelfEqFrameNormSumStatement
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSignLat
variable {D : D7}

theorem GlobalTheory.ThetaSignLat.host_facts (D : D7) : (Ideal.absNorm D.host.ccK : D.host.E) ≠ 0 ∧ D.host.sqrtMinusD ≠ 0 ∧
    D.host.xi0 * D.host.sqrtMinusD = -1 / (Ideal.absNorm D.host.ccK : D.host.E) ∧ star D.host.xi0 = -D.host.xi0 := by sorry
