-- Prove2me | Theorems.hex_39.hex_84.Thm_GlobalTheory_HolDict_TransvGroup_archM_eq
-- name    : GlobalTheory.HolDict.TransvGroup.archM_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:48:48.498553+00:00
-- url     : https://prove2.me/theorems/3984a11e-9ec2-5e33-a684-4cf62a5d9516
-- title:
--   Transv Group: arch M eq
-- statement:
--   The Transv Group construction uses the arch M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicTransvectionSubgroupEqAdelesClosed.lean#L278-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicTransvectionSubgroupEqAdelesClosed.lean#L278-L289

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Theorems.hex_94.hex_26.Thm_Formalism_IndefR_FWT_archM_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvGroup
open GlobalTheory.FockCompare
variable {D : D7}

theorem GlobalTheory.HolDict.TransvGroup.archM_eq {θ : InfFam D} (hθ : IsInfFam θ) {V : HSp D} (ξ : Fin V.rank → D.host.E) (z : GA D V) (a : AE D)
    (hz : (matHom V z).1 = 1 + a • (nilM V ξ).map (incA D)) (τ : D.what₂.Tau) :
    archM V (θ τ) z = 1 + θ τ (infPart D a) •
      vecMulVec (fun i => tauE D τ (ξ i)) (star (fun i => tauE D τ (ξ i)) ᵥ* gramAt D V τ) := by sorry
