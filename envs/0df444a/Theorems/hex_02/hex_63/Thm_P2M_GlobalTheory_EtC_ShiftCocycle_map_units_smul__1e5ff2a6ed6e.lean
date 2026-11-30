-- Prove2me | Theorems.hex_02.hex_63.Thm_P2M_GlobalTheory_EtC_ShiftCocycle_map_units_smul__1e5ff2a6ed6e
-- name    : P2M_GlobalTheory_EtC_ShiftCocycle_map_units_smul__1e5ff2a6ed6e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:26.307843+00:00
-- url     : https://prove2.me/theorems/0263eeb5-36ca-5e66-8264-d6e9b0f324af
-- title:
--   P2 M Global Theory Et C Shift Cocycle map units smul  1e5ff2a6ed6e: P2 M Global Theory Et C Shift Cocycle map units smul  1e5ff2a6ed6e
-- statement:
--   The P2 M Global Theory Et C Shift Cocycle map units smul  1e5ff2a6ed6e construction uses the P2 M Global Theory Et C Shift Cocycle map units smul  1e5ff2a6ed6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleEqChainMapShiftCompatClasses.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleEqChainMapShiftCompatClasses.lean#L95-L99

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleEqChainMapShiftCompatClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ShiftCocycle
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem P2M_GlobalTheory_EtC_ShiftCocycle_map_units_smul__1e5ff2a6ed6e {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (u : ℤˣ) (x : G) :
    f (u • x) = u • f x := by sorry

alias «GlobalTheory».«EtC».«ShiftCocycle».«map_units_smul'» := P2M_GlobalTheory_EtC_ShiftCocycle_map_units_smul__1e5ff2a6ed6e
