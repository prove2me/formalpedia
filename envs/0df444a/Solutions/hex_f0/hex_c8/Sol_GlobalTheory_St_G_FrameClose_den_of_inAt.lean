-- Prove2me | solution 1 for GlobalTheory.St.G.FrameClose.den_of_inAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:08:07.826876+00:00
-- url     : https://prove2.me/submissions/cac969c4-3b11-4695-97f1-0efe7e6e9713

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Theorems.hex_94.hex_65.Thm_GlobalTheory_St_G_FrameClose_nat_smul_mem
import Theorems.hex_32.hex_42.Thm_GlobalTheory_St_G_FrameClose_mL_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrameClose
variable {I : AutInst}
namespace GlobalTheory.St.G.FrameClose
theorem _root_.solution {g : ℕ} {w0 w : VA I} (hw0 : w0 ∈ I.Lf) (h : InAt I g g (w0 - w)) :
    ∃ c : ℕ, Nat.Coprime c g ∧ (c : I.E ⊗[I.F] Af I.F) • w ∈ I.Lf := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨c, hc, ?_⟩
  have e : (c : I.E ⊗[I.F] Af I.F) • w = (c : I.E ⊗[I.F] Af I.F) • w0 - (c : I.E ⊗[I.F] Af I.F) • (w0 - w) := by
    rw [smul_sub]; abel
  rw [e]
  exact sub_mem (nat_smul_mem c hw0) (mL_le g hm)
end GlobalTheory.St.G.FrameClose
