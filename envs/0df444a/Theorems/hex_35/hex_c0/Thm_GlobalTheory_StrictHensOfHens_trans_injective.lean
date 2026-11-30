-- Prove2me | Theorems.hex_35.hex_c0.Thm_GlobalTheory_StrictHensOfHens_trans_injective
-- name    : GlobalTheory.StrictHensOfHens.trans_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:02:27.571125+00:00
-- url     : https://prove2.me/theorems/35c08f50-4fad-4ec0-9433-b9e8c3354c5b
-- title:
--   Strict Hens Of Hens: trans injective
-- statement:
--   The Strict Hens Of Hens construction uses the trans injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneTmulOfSurjective.lean#L161-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneTmulOfSurjective.lean#L161-L171

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
open Polynomial
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]

theorem GlobalTheory.StrictHensOfHens.trans_injective (E F : Idx R Ω) (h : E ≤ F) : Function.Injective (trans R Ω E F h) := by sorry
