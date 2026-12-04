-- Prove2me | solution 1 for GlobalTheory.OneRep.Repr.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:45:56.417485+00:00
-- url     : https://prove2.me/submissions/6e54dd15-22d5-465a-a472-dff8b7b44fe2

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_70.hex_78.Def_Formalism_LocalToGlobal_PlaceMapInjectivity_MapPlInjective
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousChiDet
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.OneRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (χ : HChar E)
variable {μ χ}
open GlobalTheory.OneRep.Repr
variable {F F' : L2 (latticeGL E a) μ} {φ φ' : GA E a → ℂ}
omit [μ.IsMulRightInvariant]
namespace GlobalTheory.OneRep.Repr
theorem _root_.solution (h : Repr μ χ F φ) (c : ℂ) : Repr μ χ (c • F) (c • φ) := by
  filter_upwards [ae_quotMeasure_iff.1 (Lp.coeFn_smul c F), h] with g e1 e2
  exact e1.trans ((congrArg (c * ·) e2).trans (mul_assoc _ _ _).symm)
end GlobalTheory.OneRep.Repr
