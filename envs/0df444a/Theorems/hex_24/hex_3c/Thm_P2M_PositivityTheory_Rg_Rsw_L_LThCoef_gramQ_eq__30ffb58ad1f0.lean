-- Prove2me | Theorems.hex_24.hex_3c.Thm_P2M_PositivityTheory_Rg_Rsw_L_LThCoef_gramQ_eq__30ffb58ad1f0
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LThCoef_gramQ_eq__30ffb58ad1f0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:16:05.107883+00:00
-- url     : https://prove2.me/theorems/243c89d9-c821-59da-852f-174f44bd93b4
-- title:
--   P2 M Positivity Theory Rg Rsw L LTh Coef gram Q eq  30ffb58ad1f0: P2 M Positivity Theory Rg Rsw L LTh Coef gram Q eq  30ffb58ad1f0
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LTh Coef gram Q eq  30ffb58ad1f0 construction uses the P2 M Positivity Theory Rg Rsw L LTh Coef gram Q eq  30ffb58ad1f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThCoefA.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThCoefA.lean#L61-L61

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_be.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCoefficientOfConvergence
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvIffInnerProduct
import Definitions.hex_63.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoefA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThCoef
variable {D : D7}

theorem P2M_PositivityTheory_Rg_Rsw_L_LThCoef_gramQ_eq__30ffb58ad1f0 (W : HSp D) {n : ℕ} (x : Matrix (Fin W.rank) (Fin n) D.host.E) : gramQ W x = xᴴ * (HSpace.gram W * x) := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LThCoef».«gramQ_eq'» := P2M_PositivityTheory_Rg_Rsw_L_LThCoef_gramQ_eq__30ffb58ad1f0
