-- Prove2me | Theorems.hex_2b.hex_ef.Thm_GlobalTheory_CoordDiv_exists_of_mem
-- name    : GlobalTheory.CoordDiv.exists_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:51.223825+00:00
-- url     : https://prove2.me/theorems/2bef7429-465b-4194-8ecd-f22e373eb647
-- title:
--   Coord Div: exists of mem
-- statement:
--   The Coord Div construction uses the exists of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CoordDivisible.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CoordDivisible.lean#L25-L32

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CoordDiv
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CoordDiv.exists_of_mem (k : F) (h : algebraMap F (FiniteAdeleRing (𝓞 F) F) k ∈ intAdeles F) :
    ∃ a : 𝓞 F, (a : F) = k := by sorry
