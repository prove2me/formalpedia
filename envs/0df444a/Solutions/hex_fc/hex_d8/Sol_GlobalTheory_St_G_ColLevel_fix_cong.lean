-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.fix_cong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:25:02.73105+00:00
-- url     : https://prove2.me/submissions/89c9b9a8-8352-41b8-8800-9d6fa8c94e84

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
import Theorems.hex_84.hex_0e.Thm_GlobalTheory_St_G_ColLevel_bezout_in
import Theorems.hex_1f.hex_92.Thm_GlobalTheory_St_G_ColLevel_fmat_Lf
import Theorems.hex_cb.hex_5d.Thm_GlobalTheory_St_G_ColLevel_mem_mL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable (I : AutInst)
variable {I}
theorem solution {κ : I.Gf} (hκ : κ ∈ I.Kset) {g : ℕ} {v w : VA I} (hw : I.fmat κ *ᵥ w = w)
    (hv : v ∈ I.Lf) (hvw : InAt I g g (v - w)) : (I.fmat κ - 1) *ᵥ v ∈ mL I g := by
  obtain ⟨c, hc, hm⟩ := hvw
  obtain ⟨l, hl, e⟩ := (mem_mL I).1 hm
  have hlκ := fmat_Lf hκ hl
  have hz : (I.fmat κ - 1) *ᵥ v ∈ I.Lf := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact I.Lf.sub_mem (fmat_Lf hκ hv) hv
  have hzl : (I.fmat κ *ᵥ l - l) ∈ I.Lf := I.Lf.sub_mem hlκ hl
  have e2 : (c : I.E ⊗[I.F] Af I.F) • ((I.fmat κ - 1) *ᵥ v) =
      (g : I.E ⊗[I.F] Af I.F) • (I.fmat κ *ᵥ l - l) := by
    have e3 := congrArg (fun t => I.fmat κ *ᵥ t) e
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, hw] at e3
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub, smul_sub, ← e3, ← e]
    simp only [smul_sub]
    abel
  obtain ⟨z', hz', e4⟩ := bezout_in hc hz hzl e2
  exact (mem_mL I).2 ⟨z', hz', e4⟩
