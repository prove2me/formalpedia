-- Prove2me | solution 1 for GlobalTheory.SenMult.finrank_ker_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:45.51871+00:00
-- url     : https://prove2.me/submissions/f0a74c17-33a7-4053-95b5-07c4b16bba7c

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_60.hex_3b.Thm_GlobalTheory_Per_Sen_finrank_span_image_eq_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {O F Q : Type} [CommRing O] [Field F] [Algebra O F] [AddCommGroup Q] [Module O Q]
open Classical
theorem solution [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O F] [Module.Free O Q]
    [Module.Finite O Q] (f : Q →ₗ[O] Q) (S : Multiset F) (h : DiagWith (f.baseChange F) S) (c : O) :
    Module.finrank O (LinearMap.ker (f - c • LinearMap.id)) = S.count (algebraMap O F c) := by
  obtain ⟨m, b, e, he, rfl⟩ := h
  haveI : Module.Flat O F := IsLocalization.flat F (nonZeroDivisors O)
  have h1 : LinearMap.ker (AlgebraTensorModule.lTensor F F (f - c • LinearMap.id)) =
      Submodule.span F (b '' {s | algebraMap O F c = e s}) := by
    have h2 : ∀ s, AlgebraTensorModule.lTensor F F (f - c • LinearMap.id) (b s) =
        (e s - algebraMap O F c) • b s := fun s => by
      change (f - c • LinearMap.id).baseChange F (b s) = _
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.sub_apply, he,
        sub_smul, algebraMap_smul]
      rfl
    apply le_antisymm
    · intro x hx
      rw [b.mem_span_image]
      intro s hs
      rw [LinearMap.mem_ker, ← b.sum_repr x, map_sum] at hx
      simp only [map_smul, h2, smul_smul] at hx
      have := Fintype.linearIndependent_iff.1 b.linearIndependent _ hx s
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Finsupp.mem_support_iff.1 hs))).symm
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, h2, show algebraMap O F c = e s from hs, sub_self, zero_smul]
  rw [← Module.finrank_baseChange (R := F), (LinearMap.tensorKerEquiv F F (f - c • LinearMap.id)).finrank_eq, h1,
    GlobalTheory.Per.Sen.finrank_span_image_eq_card b b.linearIndependent, Multiset.count_map]
  rfl
