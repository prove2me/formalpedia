-- Prove2me | solution 1 for GlobalTheory.TermCoset.qi_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:23:24.860745+00:00
-- url     : https://prove2.me/submissions/6938bfa2-e2b3-49f7-aac6-2c5e521ebd40

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_84.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointTermAndLiftSameRealDoubleCoset
import Theorems.hex_9d.hex_ac.Thm_GlobalTheory_TermCoset_qi_e
import Theorems.hex_41.hex_de.Thm_P2M_GlobalTheory_TermCoset_bvec_supSub__05f8a24383b1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermCoset
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
theorem solution (C : Choice X θ) (τ : D.what₂.Tau) (a : ℕ) (w : Fin X.B.I.n → ℂ)
    (hw : w ∈ spanLt (fun b => rv X.B.I (vOf X τ) (X.eR b)) a) :
    C.Qi τ *ᵥ w ∈ supSub D.R.k D.R.rS a := by
  have hle : spanLt (fun b => rv X.B.I (vOf X τ) (X.eR b)) a ≤
      (supSub D.R.k D.R.rS a).comap (C.Qi τ).mulVecLin := by
    unfold spanLt
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    rw [qi_e C τ b]
    exact Submodule.smul_mem _ _ (bvec_supSub' a b hb)
  exact hle hw
