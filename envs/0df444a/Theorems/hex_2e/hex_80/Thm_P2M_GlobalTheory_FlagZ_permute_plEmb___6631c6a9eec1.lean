-- Prove2me | Theorems.hex_2e.hex_80.Thm_P2M_GlobalTheory_FlagZ_permute_plEmb___6631c6a9eec1
-- name    : P2M_GlobalTheory_FlagZ_permute_plEmb___6631c6a9eec1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:48:37.491047+00:00
-- url     : https://prove2.me/theorems/2e801aab-ea34-5f6e-b258-befe1e4d4fbe
-- title:
--   P2 M Global Theory Flag Z permute pl Emb   6631c6a9eec1: P2 M Global Theory Flag Z permute pl Emb   6631c6a9eec1
-- statement:
--   The P2 M Global Theory Flag Z permute pl Emb   6631c6a9eec1 construction uses the P2 M Global Theory Flag Z permute pl Emb   6631c6a9eec1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLinePermuteIndex.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLinePermuteIndex.lean#L14-L17

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_0f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndex
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem P2M_GlobalTheory_FlagZ_permute_plEmb___6631c6a9eec1 (s : ι → ι) (x : ι × Fin (N + 1)) :
    permute (N := N) s ≫ plEmb Prod.fst Prod.snd ≫ Limits.Pi.π _ x =
      plEmb Prod.fst Prod.snd ≫ Limits.Pi.π _ (s x.1, x.2) := by sorry

alias «GlobalTheory».«FlagZ».«permute_plEmb_π» := P2M_GlobalTheory_FlagZ_permute_plEmb___6631c6a9eec1
