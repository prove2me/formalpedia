-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.algebraic_square_intersection_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:09:16.71692+00:00
-- url     : https://prove2.me/submissions/0d848964-1225-476d-bc28-2335ea4073b9

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_5b.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_RelabelTransport
import Definitions.hex_39.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareIntersectionPullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_24.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumIsFieldIntersection_full_0557d8ce7b6a
import Theorems.hex_f9.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUnique_full_7fc55abaafba
import Theorems.hex_42.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_comap_map_91dd5e903145
import Theorems.hex_7d.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_exists_map_eq_b759d115fba2
import Theorems.hex_fa.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_isFieldIntersection_pull_849c0bae3c2d
import Theorems.hex_5a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_isMultiHomog_symm_3e327dafea17
import Theorems.hex_e9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Targets_Relabel_isProjVarF_map_iff_c536fdc6a750
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ) (k₀ : K) (xi2 : K → ℤ) (Q : AlgSq P d k₀ xi2), (∀ (L : Fin (d + 2) → HermLine ι) (L' : Fin (d + 2) → HermLine Q.ιW) (N : HermLine Q.ιW), (∀ j, IsSmoothHerm (L j)) → (∀ j, IsPullHerm (Q.κ 0) (Q.v 0) (L j) (L' j)) → IsSmoothHerm N → II Q.KW Q.ιW Q.PW (d + 3) (Fin.snoc L' N) = (N.a (Q.κ 1 k₀) : ℝ) * II K ι P (d + 2) L) ∧ ∀ (L : Fin (d + 3) → HermLine ι) (L' : Fin (d + 3) → HermLine Q.ιW), (∀ j, IsSmoothHerm (L j)) → (∀ j, IsPullHerm (Q.κ 1) (Q.v 1) (L j) (L' j)) → II Q.KW Q.ιW Q.PW (d + 3) L' = 0 := by
  intro hIn II hII K _ ι _ P d k₀ xi2 Q
  obtain ⟨hFam, -, -, hCM⟩ := hII
  letI := Q.finKW
  letI := Q.finιW
  refine ⟨?_, ?_⟩
  · classical
    intro L L' N hL hLL' hN
    haveI : Q.PW.IsPrime := Q.arithW.2.1.1
    let G := GroundTheory.Heights₂.Heights.Inter.genFibreOf (Q.v 0) Q.PW
    let b : FibreBlock (Q.κ 0) := ⟨Q.κ 1 k₀, Q.new⟩
    have hb : ∀ c : FibreBlock (Q.κ 0), c = b := by
      intro c
      apply Subtype.ext
      rcases Q.all c.1 with h | h
      · exact absurd h c.2
      · exact h
    let e : Unit ≃ FibreBlock (Q.κ 0) :=
      { toFun := fun _ => b, invFun := fun _ => (), left_inv := fun _ => rfl,
        right_inv := fun c => (hb c).symm }
    let hq : (u : Unit) → Q.ιW (Q.κ 1 k₀) ≃ fibreIdx Q.ιW (Q.κ 0) (e u) := fun _ => Equiv.refl _
    let I₀ : IFamily G.Φ (fun _ : Unit => Q.ιW (Q.κ 1 k₀)) := fun V _ Ls => NumbersDVR.intNum G.Φ V Ls
    have hI₀ : IsFieldIntersection I₀ := NumbersDVR.IntNumIsFieldIntersection.full G.Φ Unit _
    let J := Targets.Relabel.pullFamily e hq I₀
    have hJ : IsFieldIntersection J := Targets.Relabel.isFieldIntersection_pull e hq hI₀
    have hP := hIn.2.2.2.1.1 II hFam K ι Q.KW Q.ιW (Q.κ 0) (Q.v 0) Q.PW (d + 2) 1 G J L L' (fun _ => N)
      (Q.block 0) Q.arithW (by rw [Q.image 0]; exact Q.arithY) hJ hL hLL' (fun _ => hN)
    rw [Fin.append_right_eq_snoc, Q.image 0] at hP
    rw [hP]
    congr 1
    obtain ⟨V, hV⟩ := Targets.Relabel.exists_map_eq e hq (fibreIdeal (Q.κ 0) G)
    have hVd : IsProjVarF V 1 := by
      rw [← Targets.Relabel.isProjVarF_map_iff e hq, ← hV]
      exact hIn.2.2.2.1.2.2 K ι Q.KW Q.ιW (Q.κ 0) (Q.v 0) Q.PW (d + 2) 1 G (Q.block 0) Q.arithW
        (by rw [Q.image 0]; exact Q.arithY)
    have hVs : ∃ S : Set (MRingOver G.Φ fun _ : Unit => Q.ιW (Q.κ 1 k₀)),
        (∀ f ∈ S, IsMultiHomog f fun _ => 1) ∧ V = Ideal.span S := by
      obtain ⟨T, hT, hTs⟩ := Q.fibre_line G
      refine ⟨(Targets.Relabel.ringEquiv G.Φ e hq).symm '' T, ?_, ?_⟩
      · rintro f ⟨g, hg, rfl⟩
        exact Targets.Relabel.isMultiHomog_symm e hq (hT g hg)
      · rw [← Ideal.map_span, ← hTs, hV, Ideal.map_symm, Targets.Relabel.comap_map]
    have hL1 := hIn.2.2.2.1.2.1 G.Φ _ V I₀ hVd hVs hI₀ (N.a (Q.κ 1 k₀))
    have key : (fun j : Fin 1 => fibreDeg (Q.κ 0) N.a ∘ e) = ![fun _ : Unit => N.a (Q.κ 1 k₀)] := by
      funext j u
      fin_cases j
      rfl
    show ((I₀ (Ideal.comap (Targets.Relabel.ringEquiv G.Φ e hq) (fibreIdeal (Q.κ 0) G)) 1
      fun j => fibreDeg (Q.κ 0) N.a ∘ e : ℤ) : ℝ) = _
    rw [hV, Targets.Relabel.comap_map, key, hL1]
  · intro L L' hL hLL'
    have h := hCM K ι Q.KW Q.ιW (Q.κ 1) (Q.v 1) Q.PW (d + 2) (d + 3) 0 L L' Fin.elim0 (Q.block 1)
      Q.arithW (by rw [Q.image 1]; exact Q.arithY) (by omega) hL hLL' (fun j => j.elim0)
    simpa [Fin.append_elim0] using h
end _root_.GlobalTheory.CompanionTheory.Relay
