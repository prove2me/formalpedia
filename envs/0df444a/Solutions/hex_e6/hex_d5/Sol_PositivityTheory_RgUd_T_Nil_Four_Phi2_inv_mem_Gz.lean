-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Phi2.inv_mem_Gz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:39:24.627669+00:00
-- url     : https://prove2.me/submissions/e9f91b81-d74f-465d-8948-9adfa0a97934

import Definitions.hex_b9.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_EInjective
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four.Phi2
theorem _root_.solution {g : GL (Fin n) k} (hg : g ∈ Gz Z) : g⁻¹ ∈ Gz Z := by
  intro a ha
  have hga := hg a ha
  have h1 : (g⁻¹ : GL (Fin n) k).val * g.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : g.val * (g⁻¹ : GL (Fin n) k).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc a * (g⁻¹ : GL (Fin n) k).val
      = (g⁻¹ : GL (Fin n) k).val * (g.val * a) * (g⁻¹ : GL (Fin n) k).val := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ = (g⁻¹ : GL (Fin n) k).val * (a * g.val) * (g⁻¹ : GL (Fin n) k).val := by rw [hga]
    _ = (g⁻¹ : GL (Fin n) k).val * a := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
end PositivityTheory.RgUd.T.Nil.Four.Phi2
