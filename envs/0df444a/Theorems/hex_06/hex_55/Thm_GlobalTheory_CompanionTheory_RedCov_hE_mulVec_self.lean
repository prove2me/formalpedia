-- Prove2me | Theorems.hex_06.hex_55.Thm_GlobalTheory_CompanionTheory_RedCov_hE_mulVec_self
-- name    : GlobalTheory.CompanionTheory.RedCov.hE_mulVec_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:31:03.639722+00:00
-- url     : https://prove2.me/theorems/065567c6-115a-54fa-8275-c9a626ca1a16
-- title:
--   Red Cov: h E mul Vec self
-- statement:
--   The Red Cov construction uses the h E mul Vec self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitaryWittExtension.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitaryWittExtension.lean#L12-L29

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_e9.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov

theorem GlobalTheory.CompanionTheory.RedCov.hE_mulVec_self {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (J M : Matrix (Fin n) (Fin n) E) (hM : cT (σ : E →+* E) M * J * M = J) (w : Fin n → E) :
    hE σ J (M *ᵥ w) (M *ᵥ w) = hE σ J w w := by sorry
