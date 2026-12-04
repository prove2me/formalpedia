-- Prove2me | solution 1 for GlobalTheory.DefiniteBC.cEmb_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:10:23.781732+00:00
-- url     : https://prove2.me/submissions/898fb5a8-5d18-48e0-a14b-1fafd04255f6

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Theorems.hex_1a.hex_6f.Thm_GlobalTheory_DefiniteBC_coord_conjugate
import Theorems.hex_33.hex_fc.Thm_GlobalTheory_DefiniteBC_coord_conjAd
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DefiniteBC
open GlobalTheory.Branching GlobalTheory.ValCmp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefiniteBC
theorem _root_.solution (τ : E →+* ℂ) (x : UA E n) :
    cEmb (ComplexEmbedding.conjugate τ) x = inside₂ ℂ n (cEmb τ x) := by
  have hx : Formalism.UG.cT (conjAd E) x.1.val * 1 * x.1.val = 1 := x.2
  have h1 := congrArg (RingHom.mapMatrix ((coord τ).comp (pInf E))) hx
  rw [mul_one, map_mul, map_one] at h1
  have h2 : (cEmb (ComplexEmbedding.conjugate τ) x).valᵀ * (cEmb τ x).val = 1 := by
    rw [← h1]
    congr 1
    ext i j
    exact (coord_conjugate τ _).trans (coord_conjAd τ _).symm
  apply Units.ext
  change _ = ((cEmb τ x)⁻¹).valᵀ
  rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv h2, Matrix.transpose_transpose]
end GlobalTheory.DefiniteBC
