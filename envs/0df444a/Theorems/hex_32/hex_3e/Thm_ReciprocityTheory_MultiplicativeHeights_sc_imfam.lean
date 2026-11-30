-- Prove2me | Theorems.hex_32.hex_3e.Thm_ReciprocityTheory_MultiplicativeHeights_sc_imfam
-- name    : ReciprocityTheory.MultiplicativeHeights.sc_imfam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:04:36.851677+00:00
-- url     : https://prove2.me/theorems/323e5c3a-0cea-5f0e-bf6d-7ada0292bdac
-- title:
--   Multiplicative Heights: sc imfam
-- statement:
--   The Multiplicative Heights construction uses the sc imfam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiContractC.lean#L55-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiContractC.lean#L55-L76

import Definitions.hex_33.hex_a9.Def_ReciprocityTheory_SemistableReduction_LatSemiSt
import Definitions.hex_8a.hex_6e.Def_Lemmata_GeneralBFactSecond_Imports
import Definitions.hex_58.hex_7e.Def_ReciprocityTheory_SemistableReduction_SemiContractC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField Module

theorem ReciprocityTheory.MultiplicativeHeights.sc_imfam {K : Type} [Field K] [NumberField K] {r : ℕ} (L : Submodule (𝓞 K) (Fin r → K))
    (hL : Submodule.span K (L : Set (Fin r → K)) = ⊤) (N : Matrix (Fin r) (Fin r) K) :
    ∃ c : Fin (finrank K (LinearMap.range N.mulVecLin)) → Fin r → K,
      (∀ j, c j ∈ L) ∧ LinearIndependent K (fun j => N *ᵥ c j) := by sorry
