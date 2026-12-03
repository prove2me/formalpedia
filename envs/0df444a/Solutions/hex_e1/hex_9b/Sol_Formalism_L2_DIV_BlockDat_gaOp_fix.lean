-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.gaOp_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:41.952021+00:00
-- url     : https://prove2.me/submissions/0a5943ec-1961-4278-9c9b-3755159c7bb5

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_e2.hex_81.Thm_Formalism_L2_DIV_CSD_gaMat_mulVec_equivFun
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution (hidem : goodAt ℓ.X ℓ.P ℓ.ψ * goodAt ℓ.X ℓ.P ℓ.ψ = goodAt ℓ.X ℓ.P ℓ.ψ)
    (u : Fin (B.nV ℓ) → K) :
    B.S.gaOp B.r (goodAt ℓ.X ℓ.P ℓ.ψ) (B.S.basis.equivFun.symm ((B.vE ℓ).mulVec u)) =
      B.S.basis.equivFun.symm ((B.vE ℓ).mulVec u) := by
  have hr := (subspace_image_spec K _ (LinearMap.range (B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ)).mulVecLin)).2
  have hmem : (B.vE ℓ).mulVec u ∈ LinearMap.range (B.S.gaMat B.r (goodAt ℓ.X ℓ.P ℓ.ψ)).mulVecLin := by
    rw [← hr]
    exact LinearMap.mem_range_self _ u
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
  apply B.S.basis.equivFun.injective
  rw [← CSD.gaMat_mulVec_equivFun, LinearEquiv.apply_symm_apply, ← hw, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, ← (group_action_matrix_hom K B.S G B.r).2, hidem]
end Formalism.L2.DIV.BlockDat
