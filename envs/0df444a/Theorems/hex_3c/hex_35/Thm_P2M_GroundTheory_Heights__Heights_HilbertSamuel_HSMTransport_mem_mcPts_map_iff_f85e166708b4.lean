-- Prove2me | Theorems.hex_3c.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_mem_mcPts_map_iff_f85e166708b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_mem_mcPts_map_iff_f85e166708b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:22.54331+00:00
-- url     : https://prove2.me/theorems/3c35861b-24e3-5abd-a063-edde99111509
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mem mc Pts map iff f85e166708b4: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mem mc Pts map iff f85e166708b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mem mc Pts map iff f85e166708b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport mem mc Pts map iff f85e166708b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L328-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L328-L351

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_mem_mcPts_map_iff_f85e166708b4 [DecidableEq (Ix κ)] {I : Ideal (MRing (GlobalTheory κ))} (hI : IsMultiHomogIdeal (ι := GlobalTheory κ) I)
    {B B' : Matrix (Ix κ) (Ix κ) ℚ} (hBB' : B * B' = 1) {c : ℕ} (hc : c ≠ 0) {M : Ix κ → Ix κ → ℤ}
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (w : Ix κ → ℂ) :
    w ∈ mcPts (ι := GlobalTheory κ) (I.map (subZ M)) ↔ matActC B' w ∈ mcPts (ι := GlobalTheory κ) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«mem_mcPts_map_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_mem_mcPts_map_iff_f85e166708b4
