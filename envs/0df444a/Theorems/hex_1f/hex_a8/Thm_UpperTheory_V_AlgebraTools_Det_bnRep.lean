-- Prove2me | Theorems.hex_1f.hex_a8.Thm_UpperTheory_V_AlgebraTools_Det_bnRep
-- name    : UpperTheory.V.AlgebraTools.Det.bnRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:05.017927+00:00
-- url     : https://prove2.me/theorems/1fa8fd6b-e164-4222-b762-d3a1836635b0
-- title:
--   Det: bn Rep
-- statement:
--   The Det construction uses the bn Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/BnRepLin.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/BnRepLin.lean#L27-L52

import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_ae.hex_e9.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbitt
import Mathlib.RepresentationTheory.Semisimple
import Definitions.hex_22.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_BnRepLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix UpperTheory.V.W

theorem UpperTheory.V.AlgebraTools.Det.bnRep :
    ∀ {n : ℕ} {K G : Type} [Field K] [Group G] (ρ ρ' : G →* Matrix (Fin n) (Fin n) K),
    (∀ W : Submodule K (Fin n → K), (∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W) → ∃ W', (∀ g, ∀ v ∈ W', ρ g *ᵥ v ∈ W') ∧ IsCompl W W') →
    (∀ W : Submodule K (Fin n → K), (∀ g, ∀ v ∈ W, ρ' g *ᵥ v ∈ W) → ∃ W', (∀ g, ∀ v ∈ W', ρ' g *ᵥ v ∈ W') ∧ IsCompl W W') →
    (∀ g, (ρ g).charpoly = (ρ' g).charpoly) → ∃ P : GL (Fin n) K, ∀ g, (P : Matrix (Fin n) (Fin n) K) * ρ' g = ρ g * P := by sorry
