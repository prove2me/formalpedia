-- Prove2me | solution 2 for GlobalTheory.Mem.SRe.ConvStep.fibre_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:17.42867+00:00
-- url     : https://prove2.me/submissions/239d5f28-8da6-40b4-a0f7-dc46fe9a428d

import Mathlib
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_87.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalActIntertwines
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EvalConvGroupAlg
import Theorems.hex_0c.hex_fb.Thm_GlobalTheory_Mem_SRe_ConvStep_kset_mul
import Theorems.hex_d7.hex_c6.Thm_GlobalTheory_Mem_SRe_ConvStep_kset_inv
import Theorems.hex_ea.hex_ec.Thm_GlobalTheory_Mem_SRe_ConvStep_red_one
import Theorems.hex_20.hex_2c.Thm_Formalism_L2_SG_Pf_kset_inv
import Theorems.hex_7f.hex_0f.Thm_Formalism_L2_SG_Pf_kset_mul
import Theorems.hex_55.hex_a9.Thm_Formalism_L2_SG_PoincareInHH_Cut_kset_inv
import Theorems.hex_e9.hex_a0.Thm_Formalism_L2_SG_PoincareInHH_Cut_kset_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_53.hex_d2.Thm_PI_SymDistWork_kset_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.ConvStep
variable {D : D7}
namespace GlobalTheory.Mem.SRe.ConvStep
theorem _root_.solution (X : HidaSetting D) {red : X.B.I.Gf → G0g D.nd} (hr : IsRedHom X red) {s : X.B.I.Gf}
    (hs : s ∈ X.B.I.Kset) (x : X.B.I.Gf) :
    (x ∈ X.B.I.Kset ∧ red x = red s) ↔ s⁻¹ * x ∈ X.B.I.Kg X.B.g := by
  have hsi : s⁻¹ ∈ X.B.I.Kset := kset_inv X hs
  have hinv : red s⁻¹ = (red s)⁻¹ := by
    have h1 := hr.2.1 s⁻¹ hsi s hs
    rw [inv_mul_cancel, red_one X hr] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  constructor
  · rintro ⟨hx, hrx⟩
    have hk : s⁻¹ * x ∈ X.B.I.Kset := kset_mul X hsi hx
    refine (hr.2.2.2 _ hk).1 ?_
    rw [hr.2.1 _ hsi _ hx, hinv, hrx, inv_mul_cancel]
  · intro hk
    have hkK : s⁻¹ * x ∈ X.B.I.Kset := hk.1
    have hr1 : red (s⁻¹ * x) = 1 := (hr.2.2.2 _ hkK).2 hk
    have h2 := kset_mul X hs hkK
    rw [mul_inv_cancel_left] at h2
    refine ⟨h2, ?_⟩
    have h3 := hr.2.1 _ hs _ hkK
    rw [mul_inv_cancel_left, hr1, mul_one] at h3
    exact h3
end GlobalTheory.Mem.SRe.ConvStep
