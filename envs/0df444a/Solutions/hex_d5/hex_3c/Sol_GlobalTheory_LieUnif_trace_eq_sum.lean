-- Prove2me | solution 1 for GlobalTheory.LieUnif.trace_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:11.52051+00:00
-- url     : https://prove2.me/submissions/bdf04575-eaf2-48cb-b9b6-932a5bab29a2

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
import Theorems.hex_41.hex_11.Thm_GlobalTheory_EigenSplit_apply_mem_eigenSub
import Theorems.hex_54.hex_78.Thm_GlobalTheory_EigenSplit_isInternal_eigenSub
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieUnif
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj
namespace GlobalTheory.LieUnif
theorem _root_.solution {F O J N : Type} [Field F] [CommRing O] [Fintype J] [DecidableEq J] [AddCommGroup N] [Module F N]
    [Module.Finite F N] {σ : J → O →+* F} (hσ : IsSplitting σ) (ρ : O →+* Module.End F N) (a : O) :
    LinearMap.trace F N (ρ a) = ∑ j, (Module.finrank F (eigenSub ρ (σ j)) : F) * σ j a := by
  rw [LinearMap.trace_eq_sum_trace_restrict (isInternal_eigenSub hσ ρ) (f := ρ a)
    (fun j x hx => apply_mem_eigenSub hx a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (ρ a).restrict (fun x hx => apply_mem_eigenSub hx a : ∀ x ∈ eigenSub ρ (σ j), ρ a x ∈ eigenSub ρ (σ j)) =
      σ j a • LinearMap.id := LinearMap.ext fun x => Subtype.ext (mem_eigenSub.1 x.2 a)
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
end GlobalTheory.LieUnif
