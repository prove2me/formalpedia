-- Prove2me | Theorems.hex_18.hex_e7.Thm_GlobalTheory_DetInv_PartShift_mulVec_mem_eigenspace
-- name    : GlobalTheory.DetInv.PartShift.mulVec_mem_eigenspace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:53:21.972426+00:00
-- url     : https://prove2.me/theorems/18e7bcc5-1096-486e-a620-62f1b560188c
-- title:
--   Part Shift: mul Vec mem eigenspace
-- statement:
--   The Part Shift construction uses the mul Vec mem eigenspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfInverse.lean#L16-L29

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] {K : Type} [CommRing K] [Algebra O K]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}

theorem GlobalTheory.DetInv.PartShift.mulVec_mem_eigenspace (hIP : I * P = ρ e) (hact : ∀ x, ρ' (π x) = P * ρ x * I)
    (hπ : Function.Surjective π) (he : π e = 1) (σ : Λ →+* O) (v : Fin h → K)
    (hv : ∀ a, (ρ a).map (algebraMap O K) *ᵥ v = algebraMap O K (σ (π a)) • v) (a : Λ) :
    (ρ' a).map (algebraMap O K) *ᵥ (P.map (algebraMap O K) *ᵥ v) =
      algebraMap O K (σ a) • (P.map (algebraMap O K) *ᵥ v) := by sorry
