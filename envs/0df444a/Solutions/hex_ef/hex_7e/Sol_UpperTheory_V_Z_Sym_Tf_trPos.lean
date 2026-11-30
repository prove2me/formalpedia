-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.trPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:14:21.811994+00:00
-- url     : https://prove2.me/submissions/a498f6b0-a94b-41d2-8b43-66fb7f6639bd

import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
import Definitions.hex_41.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_TrPos
import Theorems.hex_a9.hex_0d.Thm_UpperTheory_V_Z_Sym_Tf_Vg_indep
import Theorems.hex_6f.hex_df.Thm_UpperTheory_V_Z_Sym_Tf_Vg_int
import Theorems.hex_fd.hex_3f.Thm_UpperTheory_V_Z_Sym_Tf_Vg_maps
import Theorems.hex_26.hex_f8.Thm_UpperTheory_V_Z_Sym_Tf_trace_Vg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Module
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Tf.TrPos := by
  intro Λ M _ _ _ u hc
  classical
  have hint := UpperTheory.V.Z.Sym.Tf.Vg_int (u := u) hc
  have hfin : {χ | UpperTheory.V.Z.Sym.Tf.Vg u χ ≠ ⊥}.Finite := by
    have := (UpperTheory.V.Z.Sym.Tf.Vg_indep hc).fintypeNeBotOfFiniteDimensional
    exact Set.finite_coe_iff.mp (@Finite.of_fintype _ this)
  refine ⟨hfin.toFinset, fun χ => Module.finrank ℂ (UpperTheory.V.Z.Sym.Tf.Vg u χ), ?_, ?_, ?_⟩
  · intro χ
    simp [Set.Finite.mem_toFinset, UpperTheory.V.Z.Sym.IsGenEig]
  · intro χ hχ
    rw [Set.Finite.mem_toFinset] at hχ
    exact Submodule.one_le_finrank_iff.mpr hχ
  · intro a
    rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin (fun χ => UpperTheory.V.Z.Sym.Tf.Vg_maps hc a χ)]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have h1 : Set.MapsTo ⇑(1 : Module.End ℂ M) ↑(UpperTheory.V.Z.Sym.Tf.Vg u χ) ↑(UpperTheory.V.Z.Sym.Tf.Vg u χ) :=
      fun v hv => hv
    have key := UpperTheory.V.Z.Sym.Tf.trace_Vg hc χ 1 id h1 (fun b v _ => by simp) (fun b => rfl) a
      (by simpa using UpperTheory.V.Z.Sym.Tf.Vg_maps hc a χ)
    simp only [mul_one] at key
    rw [key]
    have h2 : LinearMap.restrict (1 : Module.End ℂ M) h1 = 1 := by
      ext v
      rfl
    rw [h2, LinearMap.trace_one, mul_comm]
end UpperTheory.V.Z.Sym.Tf
