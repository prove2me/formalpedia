-- Prove2me | Theorems.hex_43.hex_e2.Thm_GlobalTheory_T_compact_transversal_double_coset
-- name    : GlobalTheory.T.compact_transversal_double_coset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:11:25.413487+00:00
-- url     : https://prove2.me/theorems/43e26bd9-84a6-570f-891b-7a3441aac5c6
-- title:
--   T: compact transversal double coset
-- statement:
--   The T construction uses the compact transversal double coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactTransversalDoubleCosetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactTransversalDoubleCosetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTransversalDoubleCoset
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_6c.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTransversalDoubleCosetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_transversal_double_coset : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Q P : Subgroup G} {x : G}, LocSec Q P x → IsClosed (P : Set G) → ∀ (B₀ : Set G), IsCompact B₀ → B₀ ∈ 𝓝 (1 : G) → ∀ (D : Set G), IsCompact D → D ⊆ dcos Q P x → ∃ C : Set P, IsCompact C ∧ ∀ g ∈ D, ∃ q ∈ Q, ∃ c ∈ C, g = q * x * c := by sorry
