-- Prove2me | Theorems.hex_0b.hex_f7.Thm_Molnar2026SmithRandomBallot_srb_neutral
-- name    : Molnar2026SmithRandomBallot.srb_neutral
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:47:42.969064+00:00
-- url     : https://prove2.me/theorems/0bf7ed92-27d6-53ba-8659-510a91928815
-- title:
--   Corollary 5.5 (i): neutrality
-- statement:
--   Renaming the candidates by a bijection renames the SRB lottery correspondingly.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (i)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_neutral {α : Type*} [DecidableEq α] {n : ℕ} {A : Finset α} {R : Profile α n} (σ : α ≃ α) (x : α) :
    srb (fun i => (R i).map σ) (A.map σ.toEmbedding) (σ x) = srb R A x := by sorry

end Molnar2026SmithRandomBallot
