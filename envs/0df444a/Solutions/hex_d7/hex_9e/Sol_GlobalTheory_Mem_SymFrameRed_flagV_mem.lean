-- Prove2me | solution 1 for GlobalTheory.Mem.SymFrameRed.flagV_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:00.852739+00:00
-- url     : https://prove2.me/submissions/97334039-a2f8-4302-89d4-1cdeabb4ee4f

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
namespace GlobalTheory.Mem.SymFrameRed
theorem _root_.solution {M : Type} [Zero M] (P : M → Prop) (h0 : P 0) {ρ k n : ℕ} {e f : Fin ρ → M} {b : Fin k → M}
    {z : M} (he : ∀ a, P (e a)) (hf : ∀ a, P (f a)) (hb : ∀ i, P (b i)) (hz : P z) (i : Fin n) :
    P (GlobalTheory.SeeConjRead.flagV ρ k n e f b z i) := by
  unfold GlobalTheory.SeeConjRead.flagV
  split_ifs
  · exact he _
  · exact hb _
  · exact hz
  · exact hf _
  · exact h0
end GlobalTheory.Mem.SymFrameRed
