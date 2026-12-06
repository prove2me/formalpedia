-- Prove2me | solution 1 for GlobalTheory.BlockSum.finrank_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:50:20.930163+00:00
-- url     : https://prove2.me/submissions/a172af4c-3563-41a6-ac24-3554098d0159

import Mathlib
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasString
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIsTheRun
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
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
open GlobalTheory GlobalTheory.BlockSum
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
variable {F : Type} [Field F] {ι : Type} [Fintype ι] {W : ι → Type} {W' : Type} [∀ i, AddCommGroup (W i)]
  [AddCommGroup W'] [∀ i, Module F (W i)] [Module F W']

theorem solution (E : W' ≃ₗ[F] (∀ i, W i)) (S' : Submodule F W') (S : ∀ i, Submodule F (W i))
    [∀ i, FiniteDimensional F ↥(S i)] (h : ∀ x, x ∈ S' ↔ ∀ i, E x i ∈ S i) :
    finrank F ↥S' = ∑ i, finrank F ↥(S i) := by
  let e : ↥S' ≃ₗ[F] (∀ i, ↥(S i)) :=
    { toFun := fun x i => ⟨E x.1 i, (h x.1).1 x.2 i⟩
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp
      invFun := fun f => ⟨E.symm (fun i => (f i).1), (h _).2 fun i => by simpa using (f i).2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun f => by ext i; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
