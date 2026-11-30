-- Prove2me | Theorems.hex_3f.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_cellMon_ne_038ee14dea4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_cellMon_ne_038ee14dea4e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:21:46.843436+00:00
-- url     : https://prove2.me/theorems/3ffb1762-4fcc-5b93-8d1c-b3b7ec790be4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read cell Mon ne 038ee14dea4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read cell Mon ne 038ee14dea4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read cell Mon ne 038ee14dea4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read cell Mon ne 038ee14dea4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L120-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L120-L129

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_cellMon_ne_038ee14dea4e {I : ∀ k, Finset (ι k)} (hI : ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0) :
    ∀ t ∈ KH.cellMon ℚ I, aeval y t ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«cellMon_ne» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_cellMon_ne_038ee14dea4e
