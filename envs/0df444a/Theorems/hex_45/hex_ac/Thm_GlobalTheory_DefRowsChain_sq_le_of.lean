-- Prove2me | Theorems.hex_45.hex_ac.Thm_GlobalTheory_DefRowsChain_sq_le_of
-- name    : GlobalTheory.DefRowsChain.sq_le_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:37:32.300309+00:00
-- url     : https://prove2.me/theorems/45aced39-27eb-5e37-ad74-95d6c60d6cba
-- title:
--   Def Rows Chain: sq le of
-- statement:
--   The Def Rows Chain construction uses the sq le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerChainMatricesWithNormBounds.lean#L217-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerChainMatricesWithNormBounds.lean#L217-L221

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_9f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCbData
import Definitions.hex_80.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormAtPairingSqLeOfValueBoundStatement
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerChainMatricesWithNormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
noncomputable section
open GlobalTheory GlobalTheory.DefRowsChain

theorem GlobalTheory.DefRowsChain.sq_le_of (a b s : ℝ) (za zb : ℂ) (ha : ((a ^ 2 : ℝ) : ℂ) = za) (hb : ((b ^ 2 : ℝ) : ℂ) = zb)
    (hs : za.re ≤ Real.exp s * zb.re) : a ^ 2 ≤ Real.exp s * b ^ 2 := by sorry
