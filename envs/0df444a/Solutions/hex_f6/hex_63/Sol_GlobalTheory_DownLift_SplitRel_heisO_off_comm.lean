-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitRel.heisO_off_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:02:03.272039+00:00
-- url     : https://prove2.me/submissions/4423eff5-c231-413f-aa3d-7df95e907dc9

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_10.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaShapeRelationDropSplitPlace
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitRel
open GlobalTheory.SplitScalar
variable {D : D7}
namespace GlobalTheory.DownLift.SplitRel
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} {E : AE D} (hcE : cA D E = E) (u y : WO S T)
    (hy : (1 - E) • y = 0) (f : WO S T → ℂ) :
    heisO ψ S T ((1 - E) • u) (heisO ψ S T y f) = heisO ψ S T y (heisO ψ S T ((1 - E) • u) f) := by
  rw [heisO_comm, symplO_smul, map_sub, map_one, hcE, hy, symplO_zero_right, AddChar.map_zero_eq_one, one_smul]
end GlobalTheory.DownLift.SplitRel
