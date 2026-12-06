-- Prove2me | Theorems.hex_18.hex_e5.Thm_PvsNP_boolean_local_rule_has_monotone_dual_rail_extension
-- name    : PvsNP.boolean_local_rule_has_monotone_dual_rail_extension
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:44.166972+00:00
-- url     : https://prove2.me/theorems/18e53dbd-2d81-58c8-b27d-7da5f632db5d
-- title:
--   Every Boolean local rule has an exact monotone dual-rail extension
-- statement:
--   Each independent input rail indicates an allowed Boolean value at its slot. The lifted output contains exactly the values obtained from permitted input words. It is monotone in the input rails and agrees exactly with the original rule on complementary singleton rails.
-- source:
--   Dual-rail encoding of a Boolean stencil by positive allowed-value predicates.

import Mathlib

theorem PvsNP.boolean_local_rule_has_monotone_dual_rail_extension {Slot : Type} (f : (Slot → Bool) → Bool) :
    let lift := fun (rail : Slot → Bool → Prop) (output : Bool) =>
      ∃ input : Slot → Bool, (∀ k, rail k (input k)) ∧ f input = output
    (∀ old new, (∀ k b, old k b → new k b) → ∀ out, lift old out → lift new out) ∧
    (∀ actual out, lift (fun k b => b = actual k) out ↔ f actual = out) := by sorry
