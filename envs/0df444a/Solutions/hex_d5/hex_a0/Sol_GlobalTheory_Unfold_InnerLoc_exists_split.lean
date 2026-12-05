-- Prove2me | solution 1 for GlobalTheory.Unfold.InnerLoc.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:35.555994+00:00
-- url     : https://prove2.me/submissions/651c585a-d6bf-489b-bee5-6f2865eefa15

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Theorems.hex_6d.hex_c8.Thm_GlobalTheory_HL_PlacesRec_exists_coeffs
import Theorems.hex_69.hex_89.Thm_GlobalTheory_HL_PlacesRec_exists_dual_basis
import Theorems.hex_78.hex_9d.Thm_GlobalTheory_Unfold_InnerLoc_phiG_surj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
theorem solution {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Λ : LV D)
    (hΛ : Submodule.IsLattice D.host.E Λ) :
    ∃ (m : ℕ) (l : Fin m → (VS D).V) (c : Fin m → Fin D.R.rS → D.host.E),
      (∀ i, l i ∈ Λ) ∧
      (∀ y ∈ Λ, ∀ i, ∃ o : 𝓞 D.host.E, (o : D.host.E) = ∑ k, c i k * phiG G y k) ∧
      (∀ y ∈ Λ, phiG G (∑ i, (∑ k, c i k * phiG G y k) • l i) = phiG G y) := by
  set Q : Submodule (𝓞 D.host.E) (Fin D.R.rS → D.host.E) :=
    Λ.map ((phiG G).restrictScalars (𝓞 D.host.E)) with hQ
  have hQl : Submodule.IsLattice D.host.E Q := by
    refine ⟨hΛ.fg.map _, ?_⟩
    rw [hQ, Submodule.map_coe]
    have e1 : (⇑((phiG G).restrictScalars (𝓞 D.host.E)) : (VS D).V → _) = ⇑(phiG G) := rfl
    rw [e1, Submodule.span_image, hΛ.span_eq_top, Submodule.map_top, phiG_surj]
  obtain ⟨m, g, ψ, hψ⟩ := GlobalTheory.HL.PlacesRec.exists_dual_basis Q hQl
  choose c hc using fun i => GlobalTheory.HL.PlacesRec.exists_coeffs Q hQl.span_eq_top (ψ i)
  have hlift : ∀ i, ∃ l ∈ Λ, phiG G l = (g i : Fin D.R.rS → D.host.E) := by
    intro i
    obtain ⟨l, hl, he⟩ := Submodule.mem_map.1 (g i).2
    exact ⟨l, hl, he⟩
  choose l hl hle using hlift
  refine ⟨m, l, c, hl, fun y hy i => ?_, fun y hy => ?_⟩
  · have hyQ : phiG G y ∈ Q := Submodule.mem_map_of_mem hy
    exact ⟨ψ i ⟨_, hyQ⟩, (hc i ⟨_, hyQ⟩).symm⟩
  · have hyQ : phiG G y ∈ Q := Submodule.mem_map_of_mem hy
    have h1 := congrArg Subtype.val (hψ ⟨_, hyQ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [map_sum]
    conv_rhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hle i, hc i ⟨_, hyQ⟩, algebraMap_smul]
