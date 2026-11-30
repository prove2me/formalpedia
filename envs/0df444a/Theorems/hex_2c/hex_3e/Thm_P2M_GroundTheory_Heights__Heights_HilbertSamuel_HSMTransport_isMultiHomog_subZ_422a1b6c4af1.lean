-- Prove2me | Theorems.hex_2c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isMultiHomog_subZ_422a1b6c4af1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isMultiHomog_subZ_422a1b6c4af1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:25.478554+00:00
-- url     : https://prove2.me/theorems/2c3e44d1-09b3-5cc7-a43c-f9b0cbbde148
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Multi Homog sub Z 422a1b6c4af1: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Multi Homog sub Z 422a1b6c4af1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Multi Homog sub Z 422a1b6c4af1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Multi Homog sub Z 422a1b6c4af1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L295-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L295-L297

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isMultiHomog_subZ_422a1b6c4af1 (M : Ix κ → Ix κ → ℤ) {f : MRing (GlobalTheory κ)} {a : Unit → ℕ}
    (h : IsMultiHomog (ι := GlobalTheory κ) f a) : IsMultiHomog (ι := GlobalTheory κ) (subZ M f) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«isMultiHomog_subZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isMultiHomog_subZ_422a1b6c4af1
