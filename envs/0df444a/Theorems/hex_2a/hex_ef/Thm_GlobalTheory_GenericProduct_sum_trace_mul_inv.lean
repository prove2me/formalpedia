-- Prove2me | Theorems.hex_2a.hex_ef.Thm_GlobalTheory_GenericProduct_sum_trace_mul_inv
-- name    : GlobalTheory.GenericProduct.sum_trace_mul_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:48:13.089016+00:00
-- url     : https://prove2.me/theorems/2aef200e-10c4-56e5-b1e5-2198ac8c4f3d
-- title:
--   Generic Product: sum trace mul inv
-- statement:
--   The Generic Product construction uses the sum trace mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericMultOneDimOf.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericMultOneDimOf.lean#L31-L40

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
import Definitions.hex_54.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMultOneDimOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericProduct
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne NumberField Module
variable {K P V : Type} [Field K] [Group P] [AddCommGroup V] [Module K V]

theorem GlobalTheory.GenericProduct.sum_trace_mul_inv [Fintype P] [CharZero K] [FiniteDimensional K V] (τ : Representation K P V) (c : P →* Kˣ) :
    ∑ h : P, LinearMap.trace K V (τ h) * (((c h)⁻¹ : Kˣ) : K) =
      (Nat.card P : K) * (finrank K (twistInv τ c).invariants : K) := by sorry
