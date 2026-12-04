-- Prove2me | Theorems.hex_38.hex_72.Thm_GlobalTheory_isLocalizedModule_of_smul_mem
-- name    : GlobalTheory.isLocalizedModule_of_smul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:55.791525+00:00
-- url     : https://prove2.me/theorems/3872db6c-f87f-5cf9-ac58-ef1c552c74f1
-- title:
--   Global Theory: is Localized Module of smul mem
-- statement:
--   The Global Theory construction uses the is Localized Module of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedLatticeFiniteProjective.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizedLatticeFiniteProjective.lean#L8-L21

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory

theorem GlobalTheory.isLocalizedModule_of_smul_mem {A : Type} [CommRing A] (f : A) {M N : Type}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (L : Submodule A M)
    (hL : ∀ x : M, f • x ∈ L) (g : M →ₗ[A] N) [IsLocalizedModule (Submonoid.powers f) g] :
    IsLocalizedModule (Submonoid.powers f) (g ∘ₗ L.subtype) := by sorry
