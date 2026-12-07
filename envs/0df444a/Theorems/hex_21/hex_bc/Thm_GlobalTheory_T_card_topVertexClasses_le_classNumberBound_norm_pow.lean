-- Prove2me | Theorems.hex_21.hex_bc.Thm_GlobalTheory_T_card_topVertexClasses_le_classNumberBound_norm_pow
-- name    : GlobalTheory.T.card_topVertexClasses_le_classNumberBound_norm_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:14:54.304557+00:00
-- url     : https://prove2.me/theorems/21bc1684-aa5a-551d-bb22-7dd3ca139142
-- title:
--   T: card top Vertex Classes le class Number Bound norm pow
-- statement:
--   The T construction uses the card top Vertex Classes le class Number Bound norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTopVertexClassesLeClassNumberBoundNormPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTopVertexClassesLeClassNumberBoundNormPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_db.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTopVertexClassesLeClassNumberBoundNormPow
import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTopVertexClassesLeClassNumberBoundNormPowStatement
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_topVertexClasses_le_classNumberBound_norm_pow : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) {U : Set T}, Std G U → (Nat.card G.ClPlus : ℝ) ≤ hBd D (G.V (.top 0)).rank * (Ideal.absNorm G.modul : ℝ) ^ ((G.V (.top 0)).rank ^ 2) := by sorry
