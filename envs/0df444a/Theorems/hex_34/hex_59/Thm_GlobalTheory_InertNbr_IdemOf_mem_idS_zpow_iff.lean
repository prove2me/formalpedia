-- Prove2me | Theorems.hex_34.hex_59.Thm_GlobalTheory_InertNbr_IdemOf_mem_idS_zpow_iff
-- name    : GlobalTheory.InertNbr.IdemOf.mem_idS_zpow_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:44.508194+00:00
-- url     : https://prove2.me/theorems/34590f60-d149-5b04-ba84-78396602df8c
-- title:
--   Idem Of: mem id S zpow iff
-- statement:
--   The Idem Of construction uses the mem id S zpow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L185-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L185-L196

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F}

theorem GlobalTheory.InertNbr.IdemOf.mem_idS_zpow_iff (h : IdemOf F Q ε) {ϖ : 𝓞 E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) (d : ℤ)
    (a : Formalism.L2.Herm.intAf F E) :
    a ∈ idS F (Q.asIdeal ^ d.toNat) ↔ (ε * iA F E (((ϖ : E) ^ d)⁻¹) + (1 - ε)) * a ∈ Formalism.L2.Herm.intAf F E := by sorry
