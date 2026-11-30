-- Prove2me | Theorems.hex_18.hex_46.Thm_GlobalTheory_CompanionTheory_HeckeSum_finsum_coset_smul_linear
-- name    : GlobalTheory.CompanionTheory.HeckeSum.finsum_coset_smul_linear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:01:04.037879+00:00
-- url     : https://prove2.me/theorems/18463e11-1add-56cd-b23f-5d6a97328b3d
-- title:
--   Hecke Sum: finsum coset smul linear
-- statement:
--   The Hecke Sum construction uses the finsum coset smul linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsumCosetSmulLinear.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsumCosetSmulLinear.lean#L7-L40

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_66.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumCosetSmulLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeSum

theorem GlobalTheory.CompanionTheory.HeckeSum.finsum_coset_smul_linear :
    ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (K : Subgroup G) (J : Type) [Fintype J] (c : J → ℂ) (f : J → G → ℂ),
      (∀ j, (Function.support fun q : G ⧸ K => f j q.out).Finite) → ∀ v : V,
      ∑ᶠ q : G ⧸ K, (∑ j, c j * f j q.out) • ρ q.out v
        = ∑ j, c j • ∑ᶠ q : G ⧸ K, f j q.out • ρ q.out v := by sorry
