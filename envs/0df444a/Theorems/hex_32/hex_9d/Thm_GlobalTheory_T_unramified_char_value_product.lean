-- Prove2me | Theorems.hex_32.hex_9d.Thm_GlobalTheory_T_unramified_char_value_product
-- name    : GlobalTheory.T.unramified_char_value_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:46.098423+00:00
-- url     : https://prove2.me/theorems/329d326e-6207-5885-ab2b-8fbc58e649cc
-- title:
--   T: unramified char value product
-- statement:
--   The T construction uses the unramified char value product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharValueProductStatement.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharValueProductStatement.lean#L16-L19

import Mathlib
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharValueProduct
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_0c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharValueProductStatement
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramified_char_value_product : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E) (v : Pl F),
    (∀ w ∈ aboveF (L := E) F v, UnrAt ν w) → ∀ l : idelesAt E (evFin F v),
    ((ν l.1 : Circle) : ℂ) = ∏ w : aboveF (L := E) F v, ((val ν w.1 ^ ordV v l w : ℂˣ) : ℂ) := by sorry
