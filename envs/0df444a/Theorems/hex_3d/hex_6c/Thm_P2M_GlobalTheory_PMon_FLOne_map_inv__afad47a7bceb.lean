-- Prove2me | Theorems.hex_3d.hex_6c.Thm_P2M_GlobalTheory_PMon_FLOne_map_inv__afad47a7bceb
-- name    : P2M_GlobalTheory_PMon_FLOne_map_inv__afad47a7bceb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:52:34.879846+00:00
-- url     : https://prove2.me/theorems/3d6c8b11-39d8-55fb-8506-da70cea52c90
-- title:
--   P2 M Global Theory PMon FLOne map inv  afad47a7bceb: P2 M Global Theory PMon FLOne map inv  afad47a7bceb
-- statement:
--   The P2 M Global Theory PMon FLOne map inv  afad47a7bceb construction uses the P2 M Global Theory PMon FLOne map inv  afad47a7bceb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FundamentalLemmaLatticeDegreeOne.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FundamentalLemmaLatticeDegreeOne.lean#L137-L140

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantEqUnramifiedMulPeriodStatement
import Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProofStatement
import Definitions.hex_77.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZeroStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FLOne
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_PMon_FLOne_map_inv__afad47a7bceb {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix n n R) (hA : IsUnit A.det) :
    (A⁻¹).map f = (A.map f)⁻¹ := by sorry

alias «GlobalTheory».«PMon».«FLOne».«map_inv'» := P2M_GlobalTheory_PMon_FLOne_map_inv__afad47a7bceb
