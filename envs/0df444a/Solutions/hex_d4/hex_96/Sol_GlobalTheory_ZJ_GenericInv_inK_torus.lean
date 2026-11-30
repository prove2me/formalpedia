-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.inK_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:38:34.742763+00:00
-- url     : https://prove2.me/submissions/18279754-386d-4651-8a62-a42ed5889f5d

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_60.hex_06.Thm_GlobalTheory_ZJ_GenericInv_appLE_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_3d.Thm_GlobalTheory_ZJ_charUnit_zero_val
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {C : Charts G.left} {d : ℕ} {c : Fin d → C.Cl} {i : splitTorus S (Fin d → ℤ) ⟶ G}
    (hT : C.Torus c i) {a} {Y : Over S} (h₁ : ⊤ ≤ (1 : Y ⟶ G).left ⁻¹ᵁ C.W a)
    (t : Y ⟶ splitTorus S (Fin d → ℤ)) : C.InK a (t ≫ i) := by
  have h := hT.stable a Y t 1 h₁
  have e : ((t ≫ i) * 1).left = (t ≫ i).left := by rw [_root_.mul_one]
  refine ⟨e ▸ h, h₁, fun j hj => ?_⟩
  have h0 := hT.inv a j hj Y t 1 h₁ h
  rw [charUnit_zero_val, map_one, _root_.one_mul] at h0
  exact (appLE_congr e.symm _ _ _ _).trans h0
end GlobalTheory.ZJ.GenericInv
