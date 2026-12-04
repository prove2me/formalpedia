-- Prove2me | solution 1 for GlobalTheory.Mem.SymFrameRed.mL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:08.503415+00:00
-- url     : https://prove2.me/submissions/5aedec33-658f-421e-9ade-369412a075e4

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Theorems.hex_6f.hex_be.Thm_Formalism_L2_SG_Pf_RowDictPf_level_mem
import Theorems.hex_f0.hex_a3.Thm_Formalism_L2_SG_Pf_RowDictPf_smul_Lf_wLf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
namespace GlobalTheory.Mem.SymFrameRed
theorem _root_.solution (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k) : mL X.B.I X.B.g ≤ wLf X (D.naut.plGw kv.1 kv.2) := by
  unfold mL
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact smul_Lf_wLf X _ _ (level_mem X kv) hx
end GlobalTheory.Mem.SymFrameRed
