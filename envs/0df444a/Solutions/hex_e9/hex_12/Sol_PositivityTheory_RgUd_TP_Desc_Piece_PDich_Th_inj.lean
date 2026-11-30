-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.PDich.Th_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T09:33:39.951177+00:00
-- url     : https://prove2.me/submissions/ce8e6bb7-7547-41c3-b907-6772a6057d1d

import Definitions.hex_6f.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ToMatrixMulVec
import Definitions.hex_ef.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_FeIsField
import Theorems.hex_5a.hex_6e.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PDich_Th_mulVec
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
import Theorems.hex_aa.hex_65.Thm_PositivityTheory_RgUd_TP_Desc_Piece_PDich_Pe_surj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul



set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PDich
variable {k : Type} [Field k] {N : ℕ} {A : Subalgebra k (Matrix (Fin N) (Fin N) k)} {e : Matrix (Fin N) (Fin N) k}
namespace PositivityTheory.RgUd.TP.Desc.Piece.PDich
theorem _root_.solution : Function.Injective (Th (k := k) (N := N) e) := by
  intro f g h
  ext w : 1
  obtain ⟨v, rfl⟩ := Pe_surj e w
  have := congrArg (· *ᵥ v) h
  simp only [Th_mulVec] at this
  exact Subtype.ext this
end PositivityTheory.RgUd.TP.Desc.Piece.PDich
