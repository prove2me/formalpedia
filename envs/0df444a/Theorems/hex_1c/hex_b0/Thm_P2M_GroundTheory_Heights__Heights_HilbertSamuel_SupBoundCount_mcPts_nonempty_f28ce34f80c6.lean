-- Prove2me | Theorems.hex_1c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mcPts_nonempty_f28ce34f80c6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mcPts_nonempty_f28ce34f80c6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:46.31805+00:00
-- url     : https://prove2.me/theorems/1cb02976-98d4-5550-89b1-0b97c9ea67d8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count mc Pts nonempty f28ce34f80c6: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count mc Pts nonempty f28ce34f80c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count mc Pts nonempty f28ce34f80c6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count mc Pts nonempty f28ce34f80c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L156-L164

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mcPts_nonempty_f28ce34f80c6 (d : HSMBlockDatum D K ι Ω) : (mcPts (mCoordIdeal d.y)).Nonempty := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«mcPts_nonempty» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mcPts_nonempty_f28ce34f80c6
