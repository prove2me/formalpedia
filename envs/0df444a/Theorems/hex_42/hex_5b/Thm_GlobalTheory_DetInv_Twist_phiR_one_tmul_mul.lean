-- Prove2me | Theorems.hex_42.hex_5b.Thm_GlobalTheory_DetInv_Twist_phiR_one_tmul_mul
-- name    : GlobalTheory.DetInv.Twist.phiR_one_tmul_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:32.906866+00:00
-- url     : https://prove2.me/theorems/425b2b40-f785-45d2-8194-baffb6f2e0eb
-- title:
--   Twist: phi R one tmul mul
-- statement:
--   The Twist construction uses the phi R one tmul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusTwistedFrame.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusTwistedFrame.lean#L50-L52

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.Twist
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]

theorem GlobalTheory.DetInv.Twist.phiR_one_tmul_mul (l : Λ) (r : RL p O Λ) :
    phiR (((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) * r) = ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) * phiR r := by sorry
