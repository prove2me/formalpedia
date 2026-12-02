-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.branching_compact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T14:38:29.476505+00:00
-- url     : https://prove2.me/submissions/90d7a29c-3637-4fc0-b771-8a9e69f0c66e

import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Definitions.hex_6e.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankFour
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_ea.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameExtension
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_4c.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialDecompositionSpectralOfBranching
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral
import Theorems.hex_37.hex_1f.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_commute_qdet
import Theorems.hex_45.hex_f8.Thm_Formalism_FourierDecayAlt_P_qr_branchingK_of
import Theorems.hex_25.hex_d6.Thm_Formalism_FourierDecayAlt_P_qr_branchingAlg_of
import Theorems.hex_60.hex_55.Thm_Formalism_FourierDecayAlt_P_qr_irredCap_of
import Theorems.hex_88.hex_74.Thm_Formalism_FourierDecayAlt_P_qr_multOne_of
import Theorems.hex_81.hex_b8.Thm_Formalism_FourierDecayAlt_P_branching_decomposition
import Theorems.hex_5e.hex_76.Thm_Formalism_FourierDecayAlt_P_exists_singular_maximal_vector
import Theorems.hex_30.hex_09.Thm_Formalism_FourierDecayAlt_P_capelli_singular
import Theorems.hex_40.hex_a6.Thm_Formalism_FourierDecayAlt_P_submodule_relations
import Theorems.hex_48.hex_ec.Thm_Formalism_FourierDecayAlt_P_top_weight_singular
import Theorems.hex_c6.hex_e7.Thm_Formalism_FourierDecayAlt_P_dual_minor
import Theorems.hex_f2.hex_db.Thm_Formalism_FourierDecayAlt_P_span_top_vectors
import Theorems.hex_6c.hex_2d.Thm_Formalism_FourierDecayAlt_P_span_singular_vectors
import Theorems.hex_99.hex_08.Thm_Formalism_FourierDecayAlt_P_stabilizer_lie_algebra
import Theorems.hex_f9.hex_21.Thm_Formalism_FourierDecayAlt_P_exists_frame_two
import Theorems.hex_73.hex_12.Thm_Formalism_FourierDecayAlt_P_qr_lieStab_of
import Theorems.hex_2b.hex_c8.Thm_Formalism_FourierDecayAlt_P_exp_generates
import Theorems.hex_9e.hex_df.Thm_Formalism_FourierDecayAlt_P_representation_exp
import Theorems.hex_f6.hex_85.Thm_Formalism_FourierDecayAlt_P_qr_ecLie_of
import Theorems.hex_01.hex_0f.Thm_Formalism_FourierDecayAlt_P_differential_operator_linear
import Theorems.hex_88.hex_b9.Thm_Formalism_FourierDecayAlt_P_qr_dOpBracket_of
import Theorems.hex_fb.hex_c8.Thm_Formalism_FourierDecayAlt_P_differential_operator_adjoint
import Theorems.hex_9b.hex_98.Thm_Formalism_FourierDecayAlt_P_qr_frameGl_of
import Theorems.hex_77.hex_b8.Thm_Formalism_FourierDecayAlt_P_qr_frameChange_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Polynomial in
lemma bk_capIndep : Formalism.FourierDecayAlt.Qr.CapIndep := by
  intro V _ _ n E β
  -- polynomial attached to M
  let g : {M : Fin n → ℤ // StrictAnti M} → Multiset ℂ := fun M => Finset.univ.val.map fun j => -(β + (M.1 j : ℂ))
  let Pm : {M : Fin n → ℤ // StrictAnti M} → ℂ[X] := fun M => ((g M).map fun a => X - C a).prod
  have hev : ∀ M w, (Pm M).eval w = Formalism.FourierDecayAlt.Qr.cpol (Formalism.FourierDecayAlt.Qr.shf β M.1) w := by
    intro M w
    simp only [Pm, g, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C,
      Formalism.FourierDecayAlt.Qr.cpol, Formalism.FourierDecayAlt.Qr.shf]
    rw [Finset.prod_eq_multiset_prod]
    congr 1; apply Multiset.map_congr rfl; intro j _; ring
  have hroots : ∀ M, (Pm M).roots = g M := fun M => roots_multiset_prod_X_sub_C _
  have hinjP : ∀ M M', Pm M = Pm M' → M = M' := by
    intro M M' h
    have hg : g M = g M' := by rw [← hroots, ← hroots, h]
    apply Subtype.ext
    refine (StrictAnti.range_inj M.2 M'.2).mp ?_
    ext x; constructor
    · rintro ⟨j, rfl⟩
      have : -(β + (M.1 j : ℂ)) ∈ g M' := hg ▸ Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val _, rfl⟩
      obtain ⟨j', _, hj'⟩ := Multiset.mem_map.mp this
      exact ⟨j', by exact_mod_cast (by linear_combination -hj' : (M'.1 j' : ℂ) = M.1 j)⟩
    · rintro ⟨j, rfl⟩
      have : -(β + (M'.1 j : ℂ)) ∈ g M := hg.symm ▸ Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val _, rfl⟩
      obtain ⟨j', _, hj'⟩ := Multiset.mem_map.mp this
      exact ⟨j', by exact_mod_cast (by linear_combination -hj' : (M.1 j' : ℂ) = M'.1 j)⟩
  -- bad set
  let S : {M : Fin n → ℤ // StrictAnti M} × {M : Fin n → ℤ // StrictAnti M} → Set ℂ :=
    fun p => if p.1 = p.2 then ∅ else {w | (Pm p.1 - Pm p.2).eval w = 0}
  have hS : ∀ p, (S p).Countable := by
    intro p
    by_cases h : p.1 = p.2
    · simp [S, h]
    · simp only [S, h, if_false]
      have hne : Pm p.1 - Pm p.2 ≠ 0 := sub_ne_zero.mpr (fun e => h (hinjP _ _ e))
      refine ((Pm p.1 - Pm p.2).roots.toFinset.finite_toSet.countable).mono ?_
      intro w hw
      simp only [Set.mem_setOf_eq] at hw
      simp [Multiset.mem_toFinset, mem_roots hne, IsRoot, hw]
  have hU : (⋃ p, S p).Countable := Set.countable_iUnion hS
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 ∉ ⋃ p, S p := by
    by_contra hc; push_neg at hc
    exact not_countable_complex (hU.mono fun w _ => hc w)
  have hinj : Function.Injective fun M : {M : Fin n → ℤ // StrictAnti M} =>
      Formalism.FourierDecayAlt.Qr.cpol (Formalism.FourierDecayAlt.Qr.shf β M.1) w0 := by
    intro M M' h
    by_contra hne
    apply hw0
    refine Set.mem_iUnion.mpr ⟨(M, M'), ?_⟩
    simp only [S, hne, if_false, Set.mem_setOf_eq, eval_sub, hev]
    simp only at h; rw [h, sub_self]
  refine ((Module.End.eigenspaces_iSupIndep (Formalism.REAL.qdet E w0)).comp hinj).mono ?_
  intro M v hv
  simp only [Function.comp_apply, Module.End.mem_eigenspace_iff]
  have := (Submodule.mem_iInf _).mp hv w0
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
  exact this

lemma bk_capStab : Formalism.FourierDecayAlt.Qr.CapStab := by
  intro V _ _ n E m hE
  have key : ∀ X : Module.End ℂ V, (∀ w, Commute X (Formalism.REAL.qdet E w)) →
      ∀ v ∈ Formalism.FourierDecayAlt.Qr.CapSp E m, X v ∈ Formalism.FourierDecayAlt.Qr.CapSp E m := by
    intro X hX v hv
    refine (Submodule.mem_iInf _).mpr fun w => ?_
    have h := (Submodule.mem_iInf _).mp hv w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h ⊢
    rw [← Module.End.mul_apply, ← (hX w).eq, Module.End.mul_apply, h, map_smul]
  refine ⟨fun a b v hv => key _ (fun w => ?_) v hv, fun X hX => key X fun w =>
    GlobalTheory.CompanionTheory.RgExhHecke.StepCharPf.commute_qdet X (fun a b => hX a b) w⟩
  exact (Formalism.REAL.qDetCentral (Module.End ℂ V) n E hE w a b).symm
theorem solution : Qr.BranchingK := by
  exact Formalism.FourierDecayAlt.P.qr_branchingK_of (Formalism.FourierDecayAlt.P.qr_branchingAlg_of Formalism.FourierDecayAlt.P.branching_decomposition bk_capIndep (Formalism.FourierDecayAlt.P.qr_irredCap_of Formalism.FourierDecayAlt.P.exists_singular_maximal_vector Formalism.FourierDecayAlt.P.capelli_singular bk_capStab Formalism.FourierDecayAlt.P.submodule_relations Formalism.FourierDecayAlt.P.top_weight_singular Formalism.FourierDecayAlt.P.dual_minor Formalism.FourierDecayAlt.P.span_top_vectors (Formalism.FourierDecayAlt.P.qr_multOne_of Formalism.FourierDecayAlt.P.exists_singular_maximal_vector Formalism.FourierDecayAlt.P.dual_minor Formalism.FourierDecayAlt.P.span_singular_vectors) Formalism.FourierDecayAlt.P.branching_decomposition bk_capIndep)) (Formalism.FourierDecayAlt.P.qr_frameGl_of (Formalism.FourierDecayAlt.P.qr_ecLie_of Formalism.FourierDecayAlt.P.differential_operator_linear (Formalism.FourierDecayAlt.P.qr_dOpBracket_of Formalism.FourierDecayAlt.P.representation_exp Formalism.FourierDecayAlt.P.differential_operator_linear Formalism.FourierDecayAlt.P.differential_operator_adjoint))) (Formalism.FourierDecayAlt.P.qr_lieStab_of Formalism.FourierDecayAlt.P.exp_generates Formalism.FourierDecayAlt.P.representation_exp (Formalism.FourierDecayAlt.P.qr_ecLie_of Formalism.FourierDecayAlt.P.differential_operator_linear (Formalism.FourierDecayAlt.P.qr_dOpBracket_of Formalism.FourierDecayAlt.P.representation_exp Formalism.FourierDecayAlt.P.differential_operator_linear Formalism.FourierDecayAlt.P.differential_operator_adjoint))) Formalism.FourierDecayAlt.P.stabilizer_lie_algebra (Formalism.FourierDecayAlt.P.qr_frameChange_of (Formalism.FourierDecayAlt.P.qr_ecLie_of Formalism.FourierDecayAlt.P.differential_operator_linear (Formalism.FourierDecayAlt.P.qr_dOpBracket_of Formalism.FourierDecayAlt.P.representation_exp Formalism.FourierDecayAlt.P.differential_operator_linear Formalism.FourierDecayAlt.P.differential_operator_adjoint)) (Formalism.FourierDecayAlt.P.qr_frameGl_of (Formalism.FourierDecayAlt.P.qr_ecLie_of Formalism.FourierDecayAlt.P.differential_operator_linear (Formalism.FourierDecayAlt.P.qr_dOpBracket_of Formalism.FourierDecayAlt.P.representation_exp Formalism.FourierDecayAlt.P.differential_operator_linear Formalism.FourierDecayAlt.P.differential_operator_adjoint)))) Formalism.FourierDecayAlt.P.exists_frame_two

