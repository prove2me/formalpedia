-- Prove2me | Theorems.hex_47.hex_c4.Thm_GlobalTheory_ConstFibreFree_projective_and_rankAtStalk_of_fibreDim
-- name    : GlobalTheory.ConstFibreFree.projective_and_rankAtStalk_of_fibreDim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:48:22.23107+00:00
-- url     : https://prove2.me/theorems/47c47eea-6124-4dc0-8b19-468704595908
-- title:
--   Const Fibre Free: projective and rank At Stalk of fibre Dim
-- statement:
--   The Const Fibre Free construction uses the projective and rank At Stalk of fibre Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRankAtStalkOfConstFibreDim.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRankAtStalkOfConstFibreDim.lean#L81-L90

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_f3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRankAtStalkOfConstFibreDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConstFibreFree

theorem GlobalTheory.ConstFibreFree.projective_and_rankAtStalk_of_fibreDim :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (M : Type) [AddCommGroup M] [Module O M]
      [Module.Finite O M] (n : ℕ), (∀ q : PrimeSpectrum O, fibreDim M q = n) →
      Module.Projective O M ∧ ∀ q : PrimeSpectrum O, Module.rankAtStalk M q = n := by sorry
