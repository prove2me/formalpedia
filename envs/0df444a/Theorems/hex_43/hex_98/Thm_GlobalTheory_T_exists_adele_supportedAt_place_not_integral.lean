-- Prove2me | Theorems.hex_43.hex_98.Thm_GlobalTheory_T_exists_adele_supportedAt_place_not_integral
-- name    : GlobalTheory.T.exists_adele_supportedAt_place_not_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:35:01.393252+00:00
-- url     : https://prove2.me/theorems/4398b485-6c12-56f5-a098-697f050d343f
-- title:
--   T: exists adele supported At place not integral
-- statement:
--   The T construction uses the exists adele supported At place not integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdeleSupportedAtPlaceNotIntegralStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdeleSupportedAtPlaceNotIntegralStatement.lean#L10-L11

import Mathlib
import Definitions.hex_71.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdeleSupportedAtPlaceNotIntegral
import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_57.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdeleSupportedAtPlaceNotIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.FinPl
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_adele_supportedAt_place_not_integral : ∀ (D : D7) (v : Pl D), ∃ u ∈ idAt D (· = v), u ∉ intAt D (· = v) := by sorry
