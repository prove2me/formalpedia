-- Prove2me | Theorems.hex_47.hex_98.Thm_GlobalTheory_DetInv_dvd_of_detElt_orders_eq
-- name    : GlobalTheory.DetInv.dvd_of_detElt_orders_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:44:23.802926+00:00
-- url     : https://prove2.me/theorems/4798274a-f7ab-5a14-9d47-bea4a2571188
-- title:
--   Det Inv: dvd of det Elt orders eq
-- statement:
--   The Det Inv construction uses the dvd of det Elt orders eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantOrdersProperty.lean#L14-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantOrdersProperty.lean#L14-L64

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementPropertyStatement
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiPropertyStatement
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatible
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfLeadOrdersEq
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfTwistedEq
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantOrdersProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.dvd_of_detElt_orders_eq : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ (N : ℕ) (Δ Δ' : RL p O Λ) (a : (Λ →+* O) → ℕ) (c : (Λ →+* O) → C) (c' : (Λ →+* O) → C), IsDetElt ε ψ N Δ → IsDetElt ε ψ N Δ' → HasOrders C ε N Δ a c → HasOrders C ε N Δ' a c' → Δ ∣ Δ' := by sorry
