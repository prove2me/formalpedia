-- Prove2me | solution 1 for GlobalTheory.OneRep.Repr.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:02:34.229459+00:00
-- url     : https://prove2.me/submissions/55f79427-ccea-444f-b76d-e25d09a77564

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
theorem _root_.solution (h : Repr μ χ F φ) (h' : Repr μ χ F' φ) : F = F' := l2DiscreteQuotient_ext_iff_lift_ae_eq.2 (h.trans h'.symm)
end GlobalTheory.OneRep.Repr
