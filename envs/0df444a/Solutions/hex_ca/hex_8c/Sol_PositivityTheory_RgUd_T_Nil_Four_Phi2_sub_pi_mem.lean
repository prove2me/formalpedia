-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Phi2.sub_pi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:39:24.854018+00:00
-- url     : https://prove2.me/submissions/db15d3b0-0fbf-49da-8d6c-ae0aa91090f8

import Definitions.hex_28.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoxInvariantSnd
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharConductorIntegersContinuousNeOneStatement
import Definitions.hex_b9.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_EInjective
import Theorems.hex_4c.hex_15.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_Z_le_Bz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {Z}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four.Phi2
theorem _root_.solution (hZ : CR Z) (h : Hyp Z) {b : Matrix (Fin n) (Fin n) k} (hb : b ∈ Bz Z) : b - piZ Z b ∈ B0 Z := by
  refine ⟨(BzL Z).sub_mem hb (Z_le_Bz Z hZ (h.pi_mem b)), ?_⟩
  show qL Z (b - piZ Z b) = 0
  rw [map_sub]
  show qZ Z b - qZ Z (piZ Z b) = 0
  rw [h.q_pi, sub_self]
end PositivityTheory.RgUd.T.Nil.Four.Phi2
