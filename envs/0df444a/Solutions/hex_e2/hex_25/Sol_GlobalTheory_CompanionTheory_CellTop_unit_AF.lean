-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellTop.unit_AF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:06:39.076573+00:00
-- url     : https://prove2.me/submissions/5ff33fe2-d94c-4e9f-a272-51ada42bad24

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_CompanionTheory_CellTop_unit_of_retract
import Theorems.hex_53.hex_fd.Thm_GlobalTheory_CompanionTheory_CellTop_continuous_pS
import Theorems.hex_d7.hex_51.Thm_GlobalTheory_CompanionTheory_CellTop_continuous_sS
import Theorems.hex_b4.hex_f3.Thm_GlobalTheory_CompanionTheory_CellTop_unit_RS
import Theorems.hex_f4.hex_93.Thm_GlobalTheory_CompanionTheory_SPartTensor_pS_sS
import Theorems.hex_78.hex_19.Thm_GlobalTheory_CompanionTheory_SPartTensor_sS_mul
import Theorems.hex_10.hex_00.Thm_GlobalTheory_CompanionTheory_SPartTensor_sS_pS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open GlobalTheory.CompanionTheory.SPartTensor
variable {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution : IsOpen {a : AF F | IsUnit (1 - sS S 1 + sS S 1 * a)} ∧
    ContinuousOn (fun a : AF F => Ring.inverse (1 - sS S 1 + sS S 1 * a)) {a : AF F | IsUnit (1 - sS S 1 + sS S 1 * a)} :=
  unit_of_retract (pS S : AF F →+* RS S) (sS S) (continuous_pS S) (continuous_sS S) sS_mul pS_sS sS_pS
    (unit_RS S).1 (unit_RS S).2
end GlobalTheory.CompanionTheory.CellTop
