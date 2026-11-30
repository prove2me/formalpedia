-- Prove2me | Theorems.hex_3d.hex_f4.Thm_GlobalTheory_CompanionTheory_RgHeFrame_commutant_cyclic_eq_zero
-- name    : GlobalTheory.CompanionTheory.RgHeFrame.commutant_cyclic_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:55.746863+00:00
-- url     : https://prove2.me/theorems/3df47990-37a6-525b-8550-593e83f23916
-- title:
--   Rg He Frame: commutant cyclic eq zero
-- statement:
--   The Rg He Frame construction uses the commutant cyclic eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantAnnihilatingVectorZero.lean#L8-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantAnnihilatingVectorZero.lean#L8-L54

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_fc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantAnnihilatingVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame

theorem GlobalTheory.CompanionTheory.RgHeFrame.commutant_cyclic_eq_zero : ∀ {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℂ) (v : Fin m → ℂ),
    IsUnit g.det → Function.Injective d → (∀ i, (g⁻¹ *ᵥ v) i ≠ 0) →
    ∀ A : Matrix (Fin m) (Fin m) ℂ, A * (g * diagonal d * g⁻¹) = (g * diagonal d * g⁻¹) * A →
      A *ᵥ v = 0 → A = 0 := by sorry
