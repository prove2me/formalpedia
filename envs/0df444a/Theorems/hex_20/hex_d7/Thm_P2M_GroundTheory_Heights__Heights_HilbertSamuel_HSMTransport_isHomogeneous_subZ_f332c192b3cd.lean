-- Prove2me | Theorems.hex_20.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isHomogeneous_subZ_f332c192b3cd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isHomogeneous_subZ_f332c192b3cd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:39.925016+00:00
-- url     : https://prove2.me/theorems/20d7d75b-779a-5e79-a2c8-88bea45a8717
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Homogeneous sub Z f332c192b3cd: P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Homogeneous sub Z f332c192b3cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Homogeneous sub Z f332c192b3cd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel HSMTransport is Homogeneous sub Z f332c192b3cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean#L55-L59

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
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isHomogeneous_subZ_f332c192b3cd (M : J → J → ℤ) {g : MvPolynomial J ℤ} {n : ℕ} (hg : g.IsHomogeneous n) :
    (subZ M g).IsHomogeneous n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HSMTransport».«isHomogeneous_subZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_isHomogeneous_subZ_f332c192b3cd
