-- Prove2me | solution 1 for GlobalTheory.GelfCentral.eword_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:01.442176+00:00
-- url     : https://prove2.me/submissions/49aa7dec-a742-4550-affb-0acf7b5c071c

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecialStatement
import Definitions.hex_a7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroupStatement
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegreeStatement
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansionStatement
import Definitions.hex_1c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension
import Theorems.hex_b4.hex_a0.Thm_GlobalTheory_GelfCentral_ec_congr
import Theorems.hex_62.hex_1a.Thm_GlobalTheory_GelfCentral_T_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_ca.hex_2d.Thm_GlobalTheory_T_matrixUnitDeriv_eq_traceFree_add_degree
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GelfCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.GelfCentral
theorem _root_.solution (hn : 1 ≤ n) (ε : Fin n → Bool) (m : ℤ) (w : List (Fin n × Fin n)) (G : V ε m) :
    ∀ x, inUJ ε x → Eword ε w G.1 x = (((w.map (Sop ε m)).prod G : V ε m) : _ → ℂ) x := by
  induction w with
  | nil => intro x _; rfl
  | cons p w ih =>
    intro x hx
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    generalize hH : (w.map (Sop ε m)).prod G = H at ih ⊢
    show Eab ε p.1 p.2 (Eword ε w G.1) x = _
    have e2 : Eab ε p.1 p.2 (Eword ε w G.1) x = Eab ε p.1 p.2 H.1 x := ec_congr ih _ hx
    rw [e2, GlobalTheory.T.matrixUnitDeriv_eq_traceFree_add_degree n hn ε m H.1 H.2.1 H.2.2 p.1 p.2 x hx]
    unfold Sop
    rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, T_apply _ _ _ hx]
    by_cases h : p.1 = p.2
    · rw [if_pos h, if_pos h, Module.algebraMap_end_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    · rw [if_neg h, if_neg h, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply, zero_mul]
end GlobalTheory.GelfCentral
