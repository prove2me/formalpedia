-- Prove2me | Theorems.hex_05.hex_ff.Thm_P2M_PositivityTheory_KcHalf2__isOpen_cone_of_hbFacts_da2dc56f6732
-- name    : P2M_PositivityTheory_KcHalf2__isOpen_cone_of_hbFacts_da2dc56f6732
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:30.788981+00:00
-- url     : https://prove2.me/theorems/05ff690c-e252-536c-93e5-cee5beec04f0
-- title:
--   P2 M Positivity Theory Kc Half2  is Open cone of hb Facts da2dc56f6732: P2 M Positivity Theory Kc Half2  is Open cone of hb Facts da2dc56f6732
-- statement:
--   The P2 M Positivity Theory Kc Half2  is Open cone of hb Facts da2dc56f6732 construction uses the P2 M Positivity Theory Kc Half2  is Open cone of hb Facts da2dc56f6732 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/Representations/BoundaryCones/ArchimedeanCones/ConeOverlaps/OpenConeCriteria/OpenConeFormulation/IsOpenConeInvariant.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/Representations/BoundaryCones/ArchimedeanCones/ConeOverlaps/OpenConeCriteria/OpenConeFormulation/IsOpenConeInvariant.lean#L14-L53

import Mathlib
import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_c0.hex_e4.Def_PositivityTheory_Representations_BoundaryCones_ArchimedeanCones_ConeOverlaps_OpenConeCriteria_OpenConeFormulation_IsOpenConeInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff ComplexOrder
open PositivityTheory PositivityTheory.KcHalf2₂
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat hb)

theorem P2M_PositivityTheory_KcHalf2__isOpen_cone_of_hbFacts_da2dc56f6732 {n : ℕ} (hH : HbFacts) : IsOpen (cone n) := by sorry

alias «PositivityTheory».«KcHalf2₂».«isOpen_cone_of_hbFacts» := P2M_PositivityTheory_KcHalf2__isOpen_cone_of_hbFacts_da2dc56f6732
