-- Prove2me | solution 1 for Formalism.IndefR.Eqv.md_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:15:41.354789+00:00
-- url     : https://prove2.me/submissions/c9edff0b-14e0-4dff-840d-a1374b1edc44

import Definitions.hex_6b.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TransportedFrame
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
import Theorems.hex_a0.hex_fc.Thm_Formalism_IndefR_Eqv_md_fun_succ
import Theorems.hex_ba.hex_ae.Thm_Formalism_IndefR_Eqv_thetaO_add
import Theorems.hex_ed.hex_f5.Thm_Formalism_IndefR_Eqv_thetaO_heis
import Theorems.hex_57.hex_06.Thm_Formalism_IndefR_Eqv_thetaO_smul
import Theorems.hex_7e.hex_08.Thm_Formalism_IndefR_Eqv_wo_real_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) {M : (Fin k → ℝ) →+ WO S T} (hM : IsRealFrame M) :
    ∀ (n : ℕ) (v : Fin n → (Fin k → ℝ)) (h : ℝ) (a : Fin k → ℝ),
      IsThetaFunO ψ S T (fun y => md (Gf ψ M f y) n v h a)
  | 0, v, h, a => by
    have : (fun y => md (Gf ψ M f y) 0 v h a) = heisO ψ S T (M a) f := rfl
    rw [this]
    exact thetaO_heis hψ hf (M a) ((wo_real_iff (M a)).mp (hM.2.1 a))
  | n + 1, v, h, a => by
    rw [md_fun_succ]
    exact thetaO_smul _ (thetaO_add (solution hψ hf hM n _ h _) (thetaO_smul _ (solution hψ hf hM n _ h _)))
end Formalism.IndefR.Eqv
