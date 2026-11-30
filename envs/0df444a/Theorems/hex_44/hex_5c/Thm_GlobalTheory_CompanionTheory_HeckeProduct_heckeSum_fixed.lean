-- Prove2me | Theorems.hex_44.hex_5c.Thm_GlobalTheory_CompanionTheory_HeckeProduct_heckeSum_fixed
-- name    : GlobalTheory.CompanionTheory.HeckeProduct.heckeSum_fixed
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:42:44.585876+00:00
-- url     : https://prove2.me/theorems/445c7dbc-38d6-4753-9704-e65d41354785
-- title:
--   Hecke Product: hecke Sum fixed
-- statement:
--   The Hecke Product construction uses the hecke Sum fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportConvolutionTriple.lean#L46-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportConvolutionTriple.lean#L46-L71

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_7a.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeProduct
variable {G M V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ G V) (K : Subgroup G) {f : G → ℂ}

theorem GlobalTheory.CompanionTheory.HeckeProduct.heckeSum_fixed (hf : (Function.support fun q : G ⧸ K => f q.out).Finite)
    (hl : ∀ k ∈ K, ∀ g, f (k * g) = f g) (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g)
    (u : V) (hu : ∀ k ∈ K, π k u = u) (k : G) (hk : k ∈ K) :
    π k (heckeSum π K f u) = heckeSum π K f u := by sorry
