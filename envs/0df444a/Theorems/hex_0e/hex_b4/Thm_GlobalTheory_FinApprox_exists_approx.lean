-- Prove2me | Theorems.hex_0e.hex_b4.Thm_GlobalTheory_FinApprox_exists_approx
-- name    : GlobalTheory.FinApprox.exists_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:26:46.925489+00:00
-- url     : https://prove2.me/theorems/0eb46ebd-1790-5d57-a0d2-4748f99a2933
-- title:
--   Fin Approx: exists approx
-- statement:
--   The Fin Approx construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalApproxFinitePointVacuumLevel.lean#L128-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalApproxFinitePointVacuumLevel.lean#L128-L158

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Definitions.hex_91.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_AddDense
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalApproxFinitePointVacuumLevel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx
import Theorems.hex_02.hex_78.Thm_GlobalTheory_AdelicApprox_exists_approx
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_BaseIdeleTriv_exists_approx
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_HeckeVal_exists_approx
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_HilbertRecip_exists_approx
import Theorems.hex_98.hex_bd.Thm_GlobalTheory_LocalGlobalChar_exists_approx
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_UnRep_SmallMat_exists_approx
import Theorems.hex_78.hex_86.Thm_PI_UnipApproxD_IntegersDenseFiniteAdeles_exists_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.NTheta (IsIdemAt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.FinApprox
variable {D : D7}

theorem GlobalTheory.FinApprox.exists_approx {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (g : GA D T) {x : WO S T} (hx : x.map (infPart D) = 0) :
    ∃ (ℓ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (w : WO S T), w.map (infPart D) = 0 ∧ heisO ψ S T w f = f ∧
      x = actO S T 1 g⁻¹ (ratW T S ℓ - GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.realPt S T ℓ) + w := by sorry
