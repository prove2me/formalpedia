-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.ptOf_mem_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:47:07.521826+00:00
-- url     : https://prove2.me/submissions/07fa8802-d34b-48dd-b9bc-205b161bc681

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_52.hex_84.Thm_P2M_GlobalTheory_TrueGeo_CutModel_ptOf___bf04eb32bf07
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ProjSpace_mem_spOpen
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution (v : Fin (N + 1) → AlgebraicClosure E) (hv : v ≠ 0) (j : Fin (N + 1)) :
    (proj F N).ι (below (ptOf F E N v hv).1) ∈ chart F N j ↔ v j ≠ 0 := by
  have h : (proj F N).ι (below (ptOf F E N v hv).1) ∈ chart F N j ↔
      IsLocalRing.closedPoint (AlgebraicClosure E) ∈ ((ptOf F E N v hv).1 ≫ (proj F N).ι) ⁻¹ᵁ chart F N j := Iff.rfl
  rw [h, ptOf_ι]
  refine (SetLike.ext_iff.1 (pt_preimage_chart _ v _ j) _).trans (mem_spOpen.trans ?_)
  exact (IsLocalRing.notMem_maximalIdeal).trans isUnit_iff_ne_zero
end GlobalTheory.TrueGeo.CutModel
