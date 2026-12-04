-- Prove2me | Theorems.hex_0e.hex_00.Thm_GlobalTheory_SerLocal_inePol_zero
-- name    : GlobalTheory.SerLocal.inePol_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:31:32.973462+00:00
-- url     : https://prove2.me/theorems/0e002db7-912c-5f72-86cd-5b91b6b6e9c6
-- title:
--   Ser Local: ine Pol zero
-- statement:
--   The Ser Local construction uses the ine Pol zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfRootsBarEq.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfRootsBarEq.lean#L15-L17

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_79.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSeriesVectorMulOfParahoricBlockCharVectorStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_35.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootsBarEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
open GlobalTheory GlobalTheory.SerLocal
variable (D : D7)

theorem GlobalTheory.SerLocal.inePol_zero (w : PlE D.host) (s) (hs : s ∈ ReciprocityTheory.Gal.Ine (F := D.host.E) (D.nd.plOm.1 w)) :
    D.naut.inePol (D.naut.lpZero w) s = 1 := by sorry
