-- Prove2me | Theorems.hex_10.hex_54.Thm_GlobalTheory_TopLevelInv_chrEq_mu_succ_succ
-- name    : GlobalTheory.TopLevelInv.chrEq_mu_succ_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:19:47.559622+00:00
-- url     : https://prove2.me/theorems/1054cbca-9962-57db-a67b-a0f85c0be39d
-- title:
--   Top Level Inv: chr Eq mu succ succ
-- statement:
--   The Top Level Inv construction uses the chr Eq mu succ succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridTupleHeckeCharacterDetIdeleEqProdLocal.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridTupleHeckeCharacterDetIdeleEqProdLocal.lean#L17-L25

import Mathlib
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIdeleCharEqProdLocOfTameAtStatement
import Definitions.hex_74.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DeterminantIdeleAtIdempotentIdempotentPartComponStatement
import Definitions.hex_e3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitaryConjAtPlaceEqDetLatticeBasisComponentStatement
import Definitions.hex_09.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaChrTied
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_d3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTupleHeckeCharacterDetIdeleEqProdLocal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
open GlobalTheory GlobalTheory.TopLevelInv

theorem GlobalTheory.TopLevelInv.chrEq_mu_succ_succ : ∀ {D : D7} {T : Type} {L : LevCh D T} {μ₀ : T}, L.Is μ₀ → ∀ (t : T) (j : ℕ), j + 1 < D.R.m → ChrEq (L.mu t (j + 1 + 1)) (muBase L (j + 1 + 1) * L.xiH t) ∧ ∀ P, (muBase L (j + 1 + 1) * L.xiH t).TameAt P := by sorry
