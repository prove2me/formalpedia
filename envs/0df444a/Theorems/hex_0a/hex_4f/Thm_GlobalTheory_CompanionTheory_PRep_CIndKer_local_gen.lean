-- Prove2me | Theorems.hex_0a.hex_4f.Thm_GlobalTheory_CompanionTheory_PRep_CIndKer_local_gen
-- name    : GlobalTheory.CompanionTheory.PRep.CIndKer.local_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:23.186293+00:00
-- url     : https://prove2.me/theorems/0a4f55b0-3afa-5fa1-adb7-861aae4c9302
-- title:
--   CInd Ker: local gen
-- statement:
--   The CInd Ker construction uses the local gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L140-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean#L140-L192

import Mathlib
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_56.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.CIndKer
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.PRep.CIndKer.local_gen (H U : Subgroup G) [U.Normal] (hUH : U ≤ H) (σ : Representation ℂ H W)
    (hσ : IsSmooth σ) (c : G) (n : H) (hn : (n : G) ∈ U) (a : W) :
    ∃ O ∈ 𝓝 (1 : G), ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      (K : Set G) ⊆ O → ∃ y ∈ twKer (cInd H σ) U 1,
        (∀ (b : H), ∀ k ∈ K, y.1.1.1 ((b : G) * c * k) = σ b (σ n a - a)) ∧
        ∀ g, g ∉ dc H K c → y.1.1.1 g = 0 := by sorry
