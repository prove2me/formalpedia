-- Prove2me | solution 1 for GlobalTheory.TypeAsm.baseFrame_real
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:58:42.829981+00:00
-- url     : https://prove2.me/submissions/ec379604-cf2b-4e32-b8d5-e3a775c71370

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_1d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProof
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_0c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseNormalFormRealFramesAtRealPlaces
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_c3.hex_f8.Thm_GlobalTheory_CovDom_ModelIso_qi_e
import Theorems.hex_59.hex_22.Thm_GlobalTheory_CovDom_ModelIso_qi_f
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_TypeAsm_BaseFrame_normal0_one
import Theorems.hex_02.hex_c0.Thm_GlobalTheory_TypeAsm_GramPf_phiV_add
import Theorems.hex_04.hex_66.Thm_GlobalTheory_TypeAsm_GramPf_phiV_herm
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TypeAsm_GramPf_phiV_smul
import Theorems.hex_50.hex_1b.Thm_GlobalTheory_TypeAsm_GramPf_phiV_span
import Theorems.hex_5c.hex_61.Thm_GlobalTheory_TypeAsm_hostC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TypeAsm.BaseFrame
theorem solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (u : D.what₂.Word) (C : Choice X 1), Std D large₂ →
    ∀ N : GlobalTheory.DegCnt.NF (HV D) D.R.rS, N.F = F0 X u → N.F' = F0 X u → N.j = 0 → N.T = Tu D u → N.ist = X.fY →
      ∀ τ : D.what₂.Tau, GlobalTheory.DegVol.IsFrameOf N D.R.k (embS D τ) (2 * Formalism.HermitianLatticesTheory.vInv D.host.E) (fun _ => 0)
        (phiV C τ) (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) 1 := by
  intro D large₂ X u C hStd N hF hF' hj hT hist τ
  have hv : Formalism.HermitianLatticesTheory.vInv D.host.E = D.host.v := (GlobalTheory.TypeAsm.hostC D large₂ hStd).2.2.1
  rw [hv]
  have hFe : ∀ a : Fin D.R.rS, (F0 X u).e a.castSucc = X.eX a := by
    intro a
    show (lf D (X.Fu u)).fl.fvec a.castSucc = X.eX a
    rw [fv_cast]
    exact congrFun (X.Fu_e u) a
  have hFz : (F0 X u).z = X.zu u := by
    show (lf D (X.Fu u)).fl.fvec (Fin.last _) = X.zu u
    rw [fv_last]
    exact X.flagZVector u
  have hpe : ∀ a : Fin D.R.rS, phiV C τ (X.eX a) =
      (((2 * D.host.v) ^ (D.R.rS - (a : ℕ)) : ℝ) : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS a) :=
    fun a => GlobalTheory.CovDom.ModelIso.qi_e X C τ a
  have hpf : ∀ a : Fin D.R.rS, phiV C τ (X.fY a) =
      ((((2 * D.host.v) ^ (D.R.rS - (a : ℕ)) : ℝ) : ℂ))⁻¹ • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI D.R.k D.R.rS a) :=
    fun a => GlobalTheory.CovDom.ModelIso.qi_f X C τ a
  have hpz : phiV C τ (X.zu u) = zB X (C.Qi τ) u τ := rfl
  obtain ⟨hzW, hzT⟩ := Formalism.L2.SG.Pf.zTr C u τ
  have hTz : 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by
    rw [hzT]; exact Formalism.L2.SG.Pf.Choice.Tr_pos D u
  refine ⟨⟨GlobalTheory.TypeAsm.GramPf.phiV_add C τ, GlobalTheory.TypeAsm.GramPf.phiV_smul C τ, GlobalTheory.TypeAsm.GramPf.phiV_herm C τ,
    GlobalTheory.TypeAsm.GramPf.phiV_span C τ⟩, hzW, hzW, hTz, ⟨1, normal0_one _ _ _ N.j_le hj _⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hF, hF', hFe, Matrix.one_mulVec, hpe]
    exact ⟨rfl, rfl⟩
  · intro b _
    rw [hist, hpf]
    push_cast
    rfl
  · rw [hF, hFz, hpz]
  · rw [hF', hFz, Matrix.one_mulVec, hpz]
