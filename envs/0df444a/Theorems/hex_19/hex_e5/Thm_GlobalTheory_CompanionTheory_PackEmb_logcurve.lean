-- Prove2me | Theorems.hex_19.hex_e5.Thm_GlobalTheory_CompanionTheory_PackEmb_logcurve
-- name    : GlobalTheory.CompanionTheory.PackEmb.logcurve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:52.545792+00:00
-- url     : https://prove2.me/theorems/19e52d1b-cffa-5266-80de-c0126cf0de17
-- title:
--   Pack Emb: logcurve
-- statement:
--   The Pack Emb construction uses the logcurve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ToL2CongrOnUnitaryBis.lean#L114-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ToL2CongrOnUnitaryBis.lean#L114-L170

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}
open Filter Topology
open scoped Matrix.Norms.Operator

theorem GlobalTheory.CompanionTheory.PackEmb.logcurve (n : ℕ) (ε : Fin n → Bool) (m : ℝ → Matrix (Fin n) (Fin n) ℂ) (Y₀ : Matrix (Fin n) (Fin n) ℂ) (s₀ : ℝ)
    (hm : ∀ i j, HasDerivAt (fun s => m s i j) (Y₀ i j) s₀) (h1 : m s₀ = 1)
    (hU : ∀ᶠ s in nhds s₀, Formalism.REAL.inUJ ε (m s)) :
    ∃ Y : ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ i j, HasDerivAt (fun s => Y s i j) (Y₀ i j) s₀) ∧ Y s₀ = 0 ∧
      ∀ᶠ s in nhds s₀, Formalism.REAL.inG ε (Y s) ∧ NormedSpace.exp (Y s) = m s := by sorry
