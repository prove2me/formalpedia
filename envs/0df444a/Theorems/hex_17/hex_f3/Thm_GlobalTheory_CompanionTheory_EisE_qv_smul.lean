-- Prove2me | Theorems.hex_17.hex_f3.Thm_GlobalTheory_CompanionTheory_EisE_qv_smul
-- name    : GlobalTheory.CompanionTheory.EisE.qv_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:46:56.875496+00:00
-- url     : https://prove2.me/theorems/17f3d2eb-ca1e-5384-b10c-71eee09c7675
-- title:
--   Eis E: qv smul
-- statement:
--   The Eis E construction uses the qv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCutc.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCutc.lean#L84-L86

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_46.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobiMapsExist
import Definitions.hex_9c.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientDataExists
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_08.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedHermSVal
import Definitions.hex_08.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousThetaKernelComponents
import Definitions.hex_f2.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCutc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b8.hex_af.Thm_GlobalTheory_SW_FourierJ_Row_qv_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisE
variable {D : D7} {n r t a b : ℕ}

theorem GlobalTheory.CompanionTheory.EisE.qv_smul {e : AE D} (he : e * e = e) (hc : cA D e = e) (V : HSp D) (b₀ : HermE D r)
    (z : Mx D V.rank r × Mx D V.rank t) : qv V b₀ (e • z.1, e • z.2) = e • qv V b₀ z := by sorry
