-- Prove2me | solution 1 for GlobalTheory.Core.Rk.ZcComm.isCarried_centreAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:31:54.724552+00:00
-- url     : https://prove2.me/submissions/59a646c2-1f30-49db-aa0b-295c2c351574

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtDOmT
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaCentreLinear
import Theorems.hex_45.hex_6b.Thm_GlobalTheory_Core_Rk_ZcComm_isCarried_smul
import Theorems.hex_c1.hex_d2.Thm_GlobalTheory_Core_Rk_ZcComm_isCarried_sum
import Theorems.hex_46.hex_e4.Thm_GlobalTheory_Core_Rk_ZcComm_isCarried_foldr
import Theorems.hex_6d.hex_ba.Thm_GlobalTheory_Core_Rk_ZcComm_isCarried_gelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ZcComm
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} (om : WRep S T)
namespace GlobalTheory.Core.Rk.ZcComm
theorem _root_.solution (θ : InfFam D) (τ : D.what₂.Tau)
    (hR : ∀ Z, IsCarried ψ om (Formalism.L2.Theta.RderC θ T τ Z)) (z : MvPolynomial ℕ ℂ) :
    IsCarried ψ om (centreAct θ τ T z) := by
  refine isCarried_sum om z.support _ fun k _ => isCarried_smul om _ ?_
  exact isCarried_foldr om _ _ fun i _ => isCarried_gelf om θ τ hR i
end GlobalTheory.Core.Rk.ZcComm
