-- Prove2me | Theorems.hex_08.hex_17.Thm_GlobalTheory_CompanionTheory_LbcKillN_exists_fixed
-- name    : GlobalTheory.CompanionTheory.LbcKillN.exists_fixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:30.629127+00:00
-- url     : https://prove2.me/theorems/0817dc66-dde3-5a3c-8f65-0ff9cb1587b5
-- title:
--   Lbc Kill N: exists fixed
-- statement:
--   The Lbc Kill N construction uses the exists fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L76-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L76-L186

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
variable {G : Type} [Group G]
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}

theorem GlobalTheory.CompanionTheory.LbcKillN.exists_fixed [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hmJ : Jm ≤ J) (htJ : Jt ≤ J) (hpJ : Jp ≤ J) (hmN : Jm ≤ Nl) (htT : Jt ≤ T) (hpN : Jp ≤ Nu)
    (hfact : ∀ x ∈ J, ∃ a ∈ Jm, ∃ b ∈ Jt, ∃ c ∈ Jp, x = a * b * c)
    (huniq : ∀ a ∈ Nl, ∀ a' ∈ Nl, ∀ b ∈ T, ∀ b' ∈ T, ∀ c ∈ Nu, ∀ c' ∈ Nu,
      a * b * c = a' * b' * c' → a = a' ∧ b = b' ∧ c = c')
    (hψp : ∀ x ∈ Jp, ψ x ∈ Jp) (hψm : ∀ x ∈ Jm, ψ⁻¹ x ∈ Jm) (hψt : ∀ x ∈ Jt, ψ⁻¹ x ∈ Jt)
    (hψNl : ∀ x ∈ Jm, ψ x ∈ Nl) (hψT : ∀ x ∈ Jt, ψ x ∈ T)
    (hψc : Continuous ψ) (hcpt : IsCompact (Jp : Set G))
    (hsh : ∀ g : G, (∀ n : ℕ, ∃ x ∈ Jp, (ψ ^ n) x = g) → g = 1) {c : G} (hc : c ∈ J) :
    ∃ p ∈ Jp, ∃ τ ∈ Jt, ∃ a ∈ Jm, c * ψ p = p * τ * a := by sorry
