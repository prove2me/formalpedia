-- Prove2me | solution 1 for GlobalTheory.HL.NmlCoset.inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:25.275982+00:00
-- url     : https://prove2.me/submissions/9634765c-3435-4a6f-bf25-86cf9f4c7dfe

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_10.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubleCosetEqIffIsometryUnipotentTranslate
import Theorems.hex_0b.hex_53.Thm_GlobalTheory_HL_NmlCoset_mem_orth_iff
import Theorems.hex_25.hex_ef.Thm_GlobalTheory_HL_NmlCoset_maps_X
import Theorems.hex_fb.hex_c5.Thm_GlobalTheory_HL_NmlCoset_symm_mem_Xa
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.NmlCoset
variable {D : D7} {T : D.host.E} (F : LFlag (VS D) D.R.rS T)
namespace GlobalTheory.HL.NmlCoset
theorem _root_.solution {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ NRat F) : n⁻¹ ∈ NRat F := by
  refine ⟨(Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hn.1, ?_, ?_⟩
  · intro j x hx
    show n.symm x - x ∈ Xflag F j
    have hy := symm_mem_Xa F hn j x hx
    have h := hn.2.1 j (n.symm x) hy
    rw [LinearEquiv.apply_symm_apply] at h
    have e : n.symm x - x = -(x - n.symm x) := by abel
    rw [e]; exact (Xflag F j).neg_mem h
  · intro x hx
    show n.symm x - x ∈ Xsp F
    have hy : n.symm x ∈ orth (VS D) (Xsp F) := by
      rw [mem_orth_iff] at hx ⊢
      intro v hv
      have hi := hn.1 v (n.symm x)
      rw [LinearEquiv.apply_symm_apply] at hi
      rw [← hi]
      exact hx _ (maps_X F hn v hv)
    have h := hn.2.2 (n.symm x) hy
    rw [LinearEquiv.apply_symm_apply] at h
    have e : n.symm x - x = -(x - n.symm x) := by abel
    rw [e]; exact (Xsp F).neg_mem h
end GlobalTheory.HL.NmlCoset
