-- Prove2me | Theorems.hex_29.hex_dc.Thm_PositivityTheory_SA_units_fd
-- name    : PositivityTheory.SA.units_fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:39:03.90661+00:00
-- url     : https://prove2.me/theorems/29dcdd69-95a0-4b36-bfc3-ea4fc1167469
-- title:
--   SA: units fd
-- statement:
--   The SA construction uses the units fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L10-L33

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology

theorem PositivityTheory.SA.units_fd (k R : Type) [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] [T1Space k] [CommRing R]
    [Algebra k R] [Module.Finite k R] [TopologicalSpace R] [IsModuleTopology k R] (x : R) (hx : IsUnit x) :
    (∀ᶠ y in 𝓝 x, IsUnit y) ∧ ContinuousAt Ring.inverse x := by sorry
