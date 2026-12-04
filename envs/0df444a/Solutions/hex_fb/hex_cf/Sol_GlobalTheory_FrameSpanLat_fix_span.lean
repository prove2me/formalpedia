-- Prove2me | solution 1 for GlobalTheory.FrameSpanLat.fix_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:07:29.862475+00:00
-- url     : https://prove2.me/submissions/e029cdaf-0ebc-492c-90c3-d5e6d2c765d6

import Mathlib
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Theorems.hex_cd.hex_83.Thm_GlobalTheory_FrameSpanLat_localComplementUnitary_fixes_both_frames
import Theorems.hex_bb.hex_62.Thm_GlobalTheory_FrameSpanLat_frame_ne_zero
import Theorems.hex_32.hex_d7.Thm_GlobalTheory_FrameSpanLat_frFac_unit
import Theorems.hex_04.hex_92.Thm_GlobalTheory_FrameSpanLat_xplus_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameSpanLat
variable {D : D7}
namespace GlobalTheory.FrameSpanLat
theorem _root_.solution {u u' : D.what₂.Word}
    (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS)
    (hB : Based Z FP (Tu D u) (Tu D u') F F') (hR : ∀ p, (FP p).RelG (LocNG.theta (Z.M p))) (p : PlF D)
    {g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p} (hg : g ∈ (FP p).UW0) :
    Xplus F ⊔ Xplus F' ≤ fixSub p g := by
  have hN := (hR p).2.2.2.2.2.2
  refine sup_le (xplus_le F _ fun a => ?_) (xplus_le F' _ fun a => ?_)
  · have hfa := (localComplementUnitary_fixes_both_frames (FP p) hg a).1
    have hne := frame_ne_zero (FP p).A hN.2.1 a
    rw [(hB p).1] at hfa hne
    have hu := frFac_unit Z.δ a _ hne
    show g (baseChange₂ D p (frame F a)) = baseChange₂ D p (frame F a)
    rw [map_smul] at hfa
    exact hu.smul_left_cancel.mp hfa
  · have hfa := (localComplementUnitary_fixes_both_frames (FP p) hg a).2
    have hne := frame_ne_zero (FP p).B hN.2.2.2.1 a
    rw [(hB p).2.1] at hfa hne
    have hu := frFac_unit Z.δ a _ hne
    show g (baseChange₂ D p (frame F' a)) = baseChange₂ D p (frame F' a)
    rw [map_smul] at hfa
    exact hu.smul_left_cancel.mp hfa
end GlobalTheory.FrameSpanLat
