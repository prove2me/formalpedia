-- Prove2me | Theorems.hex_24.hex_b1.Thm_GlobalTheory_GenFiniteFibre_eq_genericPoint_of_apply_eq
-- name    : GlobalTheory.GenFiniteFibre.eq_genericPoint_of_apply_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:54:44.529331+00:00
-- url     : https://prove2.me/theorems/24b19a43-185a-5cf2-a909-0e2f3efbe793
-- title:
--   Gen Finite Fibre: eq generic Point of apply eq
-- statement:
--   The Gen Finite Fibre construction uses the eq generic Point of apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPreimageGeneric.lean#L33-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPreimageGeneric.lean#L33-L65

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteFibre

theorem GlobalTheory.GenFiniteFibre.eq_genericPoint_of_apply_eq : ∀ (T T' : Scheme.{0}) [IsIntegral T] [IsIntegral T'] (ρ : T' ⟶ T) (d : ℕ), IsGenFinite ρ d → ∀ x : T', ρ x = genericPoint T → x = genericPoint T' := by sorry
