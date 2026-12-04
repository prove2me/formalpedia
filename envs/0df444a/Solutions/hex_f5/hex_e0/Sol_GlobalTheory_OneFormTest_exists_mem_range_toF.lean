-- Prove2me | solution 1 for GlobalTheory.OneFormTest.exists_mem_range_toF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:08.210318+00:00
-- url     : https://prove2.me/submissions/2c1dcc03-7002-4f14-9edb-c0a161c22405

import Mathlib
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Theorems.hex_d8.hex_3a.Thm_GlobalTheory_OneFormTest_mem_span_of_ker
import Theorems.hex_3a.hex_83.Thm_GlobalTheory_OneFormTest_exists_orth
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_OneFormTest_csum_gaOp_good
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_0d.hex_b4.Thm_Formalism_HN_Rerealization_inner_eq
import Theorems.hex_21.hex_6f.Thm_Formalism_IndefR_Links_Tw_inner_eq
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_74.hex_e1.Thm_GlobalTheory_EquivariantEuclideanComplex_orth_span
import Theorems.hex_28.hex_d1.Thm_GlobalTheory_OneForm_asAlg_eq_sum
import Theorems.hex_e7.hex_72.Thm_GlobalTheory_OneForm_range_toF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneFormTest
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J} (X : CxData F.amb)
variable {X}
namespace GlobalTheory.OneFormTest
theorem _root_.solution {s : ℕ} (hF : F.Ok s) (hT : FormsTie X) (hg : ThroughGood X)
    (hr : GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.RowTest X) (t : T) (x : (F.R t).S.Forms) :
    ∃ z ∈ LinearMap.range ((F.R t).toF (F.lvl ⊥ 1) (X.Z t)), X.Θ t (X.jR t z) = X.Θ t (X.jR t x) := by
  obtain ⟨n, ψ, hψ, hrat⟩ := hr
  haveI : FiniteDimensional K (F.amb.FR t) := Module.Finite.of_basis (F.R t).S.basis
  obtain ⟨k, hk, horth⟩ := exists_orth (X.jR t) (hT.inj t) (fun a b => ⟨_, (hT.inner_eq t a b).symm⟩)
    (LinearMap.ker ((X.Θ t).comp (X.jR t))) x
  have hk' : X.Θ t (X.jR t k) = 0 := hk
  refine ⟨(F.R t).S.gaOp (F.R t).r (goodAt F.X ⊥ 1) (x - k), ?_, ?_⟩
  · rw [GlobalTheory.OneForm.range_toF]
    refine ⟨?_, x - k, ?_⟩
    · change X.jR t _ ∈ LinearMap.range (LinearMap.adjoint (X.Θ t))
      rw [← LinearMap.orthogonal_ker, Submodule.mem_orthogonal]
      intro u hu
      refine GlobalTheory.EquivariantEuclideanComplex.orth_span ?_ u (mem_span_of_ker ψ hψ (X.jR t) (hT.span t) (X.Θ t) (hrat t) hu)
      rintro _ ⟨a, ha, rfl⟩
      have h1 := horth ((F.R t).S.gaOp (F.R t).r (goodAt F.X ⊥ 1) a) ((hg t a).trans ha)
      refine ((hT.inner_eq t _ _).trans ?_).trans (((hT.inner_eq t _ _).symm).trans h1)
      rw [csum_gaOp_good (F.R t) hF.conj (hF.what₂ t) hF.irr]
    · rw [GlobalTheory.OneForm.asAlg_eq_sum, CSD.gaOp, LinearMap.sum_apply]
      rfl
  · refine (hg t _).trans ?_
    have e : X.jR t (x - k) = X.jR t x - X.jR t k := map_sub (X.jR t) x k
    exact (congrArg (X.Θ t) e).trans (by rw [map_sub, hk', sub_zero])
end GlobalTheory.OneFormTest
