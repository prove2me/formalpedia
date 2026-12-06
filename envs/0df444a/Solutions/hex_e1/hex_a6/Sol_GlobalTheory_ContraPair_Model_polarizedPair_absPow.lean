-- Prove2me | solution 1 for GlobalTheory.ContraPair.Model.polarizedPair_absPow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:59.485655+00:00
-- url     : https://prove2.me/submissions/ae65ce6e-1924-493a-a4c8-a6ac6542d103

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_9d.hex_6d.Thm_GlobalTheory_ContraPair_Model_dualIsConj_line_iff
import Theorems.hex_b0.hex_bc.Thm_GlobalTheory_ContraPair_Model_paired_line_iff
import Theorems.hex_a2.hex_5b.Thm_GlobalTheory_ContraPair_Model_polarizedPair_line_iff
import Theorems.hex_56.hex_4b.Thm_GlobalTheory_ContraPair_Model_sc_barK
import Theorems.hex_5a.hex_65.Thm_GlobalTheory_CuspRep_continuous_infId
import Theorems.hex_b5.hex_b2.Thm_GlobalTheory_CuspRep_fderiv_extZero
import Theorems.hex_84.hex_f1.Thm_GlobalTheory_CuspRep_mulChi_one
import Theorems.hex_34.hex_96.Thm_GlobalTheory_HeightCounting_Blocks_isPolarized_twist_absPow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace CuspSub
variable (π π' : CuspSub E a)
end CuspSub
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CuspRep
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
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
theorem solution (s : ℝ) : ∃ χ, PolarizedPair (line le_rfl (GlobalTheory.HeckeGal.Model.absPow L s)) χ := by
  have h : (CuspSub.triv L (le_refl 1)).IsCsd := by
    have h2 := (dualIsConj_line_iff (L := L) (le_refl 1) 1).1 (by
      refine (paired_line_iff _ _ _ _).2 ⟨fun k => ?_, fun k => sc_barK 1 k, fun X => ?_⟩
      · simp [sc, conjOp, opMul, opTriv, opAdd, chiDet]
      · have h0 : dchi (1 : HChar L) = 0 := fderiv_extZero (continuous_chiInf 1) fun z => by simp [chiInf]
        simp [sc, conjOp, opTriv, opAdd, h0])
    rwa [line, CuspSub.twist_one] at h2
  exact ⟨_, (polarizedPair_line_iff _ _ _).2 (GlobalTheory.HeightCounting.Blocks.isPolarized_twist_absPow h s)⟩
