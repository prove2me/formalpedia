-- Prove2me | Theorems.hex_40.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:10.226166+00:00
-- url     : https://prove2.me/theorems/405d0c24-1883-564f-9c35-138b934ff6de
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mk 005246ee0b4a: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mk 005246ee0b4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mk 005246ee0b4a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mk 005246ee0b4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsReductionComplex.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsReductionComplex.lean#L83-L86

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreSectionLift
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a (y : (Σ k, ι k) → Ω) (p : ℕ) (I : ∀ k, Finset (ι k))
    (m : MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ) (t : KH.cellMon ℤ I) :
    redLoc y p I (LocalizedModule.mk m t) = LocalizedModule.mk (redRing y p m) ⟨_, map_mem_cellMon p t.2⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«redLoc_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
