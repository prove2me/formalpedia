-- Prove2me | Theorems.hex_31.hex_d5.Thm_GlobalTheory_KJRealLive_comb_smul
-- name    : GlobalTheory.KJRealLive.comb_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:30:44.259557+00:00
-- url     : https://prove2.me/theorems/31d535f0-bea6-5092-8ec9-0e1663abb822
-- title:
--   KJReal Live: comb smul
-- statement:
--   The KJReal Live construction uses the comb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LivechartKernelVectorsRealPointsDetPowers.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LivechartKernelVectorsRealPointsDetPowers.lean#L27-L31

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_c4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmPureTensorOOnb
import Definitions.hex_07.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCharExponentInfinityKernelShiftStatement
import Definitions.hex_35.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteLiftCommLevelPrimeOperators
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_49.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LivechartKernelVectorsRealPointsDetPowers
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KJRealLive

theorem GlobalTheory.KJRealLive.comb_smul {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} (c : WO S T →₀ ℂ) (x : ℂ) (f : WO S T → ℂ) :
    comb ψ S T c (x • f) = x • comb ψ S T c f := by sorry
