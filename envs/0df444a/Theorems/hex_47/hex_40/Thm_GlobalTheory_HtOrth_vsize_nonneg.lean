-- Prove2me | Theorems.hex_47.hex_40.Thm_GlobalTheory_HtOrth_vsize_nonneg
-- name    : GlobalTheory.HtOrth.vsize_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:09:06.802136+00:00
-- url     : https://prove2.me/theorems/47407fac-841c-4a9a-8018-00c376cff416
-- title:
--   Ht Orth: vsize nonneg
-- statement:
--   The Ht Orth construction uses the vsize nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VsizeNonneg.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VsizeNonneg.lean#L33-L33

import Mathlib
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtOrth
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped NNReal
variable {D : D7}

theorem GlobalTheory.HtOrth.vsize_nonneg {n : ℕ} (x : Fin n → AE D) : 0 ≤ vsize x := by sorry
