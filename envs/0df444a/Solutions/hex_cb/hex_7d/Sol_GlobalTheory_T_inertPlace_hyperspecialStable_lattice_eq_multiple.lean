-- Prove2me | solution 1 for GlobalTheory.T.inertPlace_hyperspecialStable_lattice_eq_multiple
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:17:00.388349+00:00
-- url     : https://prove2.me/submissions/f8823e06-d54e-4366-9749-a14db042b432

import Mathlib
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceHyperspecialStableLatticeEqMultiple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_03.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceHyperspecialStableLatticeEqMultipleStatement
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_11.hex_c2.Thm_GlobalTheory_InertDoubleCoset_bc_mem_UJ_one
import Theorems.hex_60.hex_29.Thm_GlobalTheory_InertDoubleCoset_bc_mem_range_iff
import Theorems.hex_c6.hex_c7.Thm_GlobalTheory_InertDoubleCoset_conj_mem_UJ
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_InertDoubleCoset_inert_of_idem
import Theorems.hex_33.hex_96.Thm_GlobalTheory_InertDoubleCoset_inv_frame
import Theorems.hex_20.hex_e2.Thm_GlobalTheory_InertDoubleCoset_mem_KsphC_iff
import Theorems.hex_3e.hex_db.Thm_GlobalTheory_InertDoubleCoset_mem_range_iff
import Theorems.hex_b4.hex_75.Thm_GlobalTheory_InertLatMult_coord_mul
import Theorems.hex_ae.hex_49.Thm_GlobalTheory_InertLatMult_coord_mulVec
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_PlaceComp_evF_ext
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_PlaceComp_evF_finP_incl
import Theorems.hex_24.hex_fe.Thm_GlobalTheory_PlaceComp_evF_sgT_ne
import Theorems.hex_b0.hex_8e.Thm_GlobalTheory_PlaceComp_evF_sgT_self
import Theorems.hex_a6.hex_b0.Thm_GlobalTheory_PlaceComp_exists_orthonormal
import Theorems.hex_6b.hex_77.Thm_GlobalTheory_PlaceComp_isIdemOf_algebraMap
import Theorems.hex_5e.hex_0b.Thm_GlobalTheory_PlaceComp_locMat_val
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_PlaceComp_mem_lamHat_iff
import Theorems.hex_bd.hex_30.Thm_GlobalTheory_PlaceComp_mem_ordAt_iff
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_PlaceComp_unramified
import Theorems.hex_10.hex_17.Thm_GlobalTheory_SphLabelOps_exists_real_unif
import Theorems.hex_d3.hex_d7.Thm_GlobalTheory_SphLabelOps_unif_ne_zero
import Theorems.hex_93.hex_b8.Thm_GlobalTheory_T_adelicUnitary_supportedAtFinitePlace_eq_localUnitary
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_T_exists_complexConj_isometry_inert_completion
import Theorems.hex_02.hex_08.Thm_GlobalTheory_T_exists_ringEquiv_tensor_inert_adicCompletion
import Theorems.hex_df.hex_cc.Thm_GlobalTheory_T_localOrderCompletion_surjective_from_integralAdeles
import Theorems.hex_d7.hex_dc.Thm_GlobalTheory_T_stabilises_completedLattice_iff_localMatrix_integral
import Theorems.hex_0f.hex_be.Thm_GlobalTheory_T_stable_lattice_eq_zpow_std_inert_completion
import Theorems.hex_d4.hex_ca.Thm_GlobalTheory_UnramCompletion_intValuation_eq_of_notMem_sq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory.PlaceComp GlobalTheory.SelfDualGenus GlobalTheory.InertLatMult
theorem GlobalTheory.InertLatMult.lattice_eq_mult : ∀ {D : D7} (V : HSp D) (P : Pl D.host.E) (e : Formalism.L2.Theta.AE D), (∃ v ε, IsPlaceIdem D v ε ∧ e = algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) ε) → (∀ x : 𝓞 D.host.E, x ≠ 0 → (x ∈ P.asIdeal ↔ finPart D (e * incA D ((x : D.host.E)⁻¹)) ∉ intAE D)) → ∀ (M : AddSubgroup (Fin V.rank → (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))), (∀ a ∈ intAE D, ∀ z ∈ M, a • z ∈ M) → (∀ z ∈ M, finPart D (e) • z = z) → (∃ N : ℕ, 0 < N ∧ (∀ y ∈ Formalism.L2.NTheta.LamHat V, ((N : ℕ) : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) • (finPart D (e) • y) ∈ M) ∧ ∀ z ∈ M, ((N : ℕ) : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) • z ∈ Formalism.L2.NTheta.LamHat V) → (∀ g : GA D V, g ∈ KsphC V ∅ → SuppF V (e) g → ∀ z ∈ M, (finMat D.sp.cm.sig V.gram g).mulVec z ∈ M) → ∃ c : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E), IsUnit c ∧ ∀ z, z ∈ M ↔ (finPart D (e) • z = z ∧ c • z ∈ Formalism.L2.NTheta.LamHat V) := by
  intro D V P e he hP M hMa hMe hN hG
  obtain ⟨v, ε, ⟨α, rfl, a1, a2⟩, rfl⟩ := he
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  have hI := GlobalTheory.PlaceComp.isIdemOf_algebraMap (E := D.host.E) a1 a2
  obtain ⟨x0, y, hy, hy1, hy2⟩ := GlobalTheory.SphLabelOps.exists_real_unif D P
  have hin := GlobalTheory.InertDoubleCoset.inert_of_idem (E := D.host.E) hI hP ⟨x0, y, hy, hy1, hy2⟩
  haveI := GlobalTheory.PlaceComp.unramified (E := D.host.E) D.sp.cm
  obtain ⟨σ, π, hσE, hσσ, hσv, hσx, hσπ, hπ⟩ := GlobalTheory.T.exists_complexConj_isometry_inert_completion D.host.E v P hin
  obtain ⟨ψ, hψE, hψσ, hψO⟩ := GlobalTheory.T.exists_ringEquiv_tensor_inert_adicCompletion D.host.E v P hin σ hσE hσv
  obtain ⟨h, hfr, hon⟩ := GlobalTheory.PlaceComp.exists_orthonormal D.sp.cm V v
  obtain ⟨s1, -, s3⟩ := GlobalTheory.T.adelicUnitary_supportedAtFinitePlace_eq_localUnitary _ D.host.E D.sp.cm V v _ hI
  set e : Formalism.L2.Theta.AE D := algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) (pairA D.host.F 0 α) with he_def
  set fe := finPart D e with hfe_def
  let ψ' : (Fv D.host.F v ⊗[D.host.F] D.host.E) →+* P.adicCompletion D.host.E := ψ
  let X := coord (D := D) (n := V.rank) v h ψ'
  have hfe1 : evF D.host.E v fe = 1 := hI.2.1
  have hfe0 : ∀ w, w ≠ v → evF D.host.E w fe = 0 := hI.2.2
  have hfe : fe * fe = fe := evF_ext fun w => by
    by_cases hw : w = v
    · subst hw; rw [map_mul, hfe1, mul_one]
    · rw [map_mul, hfe0 w hw, mul_zero]

  have supp0 : ∀ z : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E,
      (∀ i, fe * z i = z i) → ∀ w, w ≠ v → ∀ i, evF D.host.E w (z i) = 0 := fun z hz w hw i => by
    rw [← hz i, map_mul, hfe0 w hw, zero_mul]
  have hinj : ∀ z z' : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E,
      (∀ i, fe * z i = z i) → (∀ i, fe * z' i = z' i) → X z = X z' → z = z' := by
    intro z z' hz hz' e0
    have e1 : ((h⁻¹).1 *ᵥ fun j => evF D.host.E v (z j)) = ((h⁻¹).1 *ᵥ fun j => evF D.host.E v (z' j)) :=
      funext fun i => ψ.injective (congrFun e0 i)
    have e2 : (fun j => evF D.host.E v (z j)) = (fun j => evF D.host.E v (z' j)) := by
      have := congrArg (fun w => h.1 *ᵥ w) e1
      simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] using this
    funext i
    refine evF_ext fun w => ?_
    by_cases hw : w = v
    · subst hw; exact congrFun e2 i
    · rw [supp0 z hz w hw i, supp0 z' hz' w hw i]
  have hsurj : ∀ w : Fin V.rank → P.adicCompletion D.host.E, ∃ z, (∀ i, fe * z i = z i) ∧ X z = w := by
    intro w
    refine ⟨fun j => sgT D.host.E v ((h.1 *ᵥ fun i => ψ.symm (w i)) j), fun i => ?_, ?_⟩
    · refine evF_ext fun u => ?_
      by_cases hu : u = v
      · subst hu; rw [map_mul, hfe1, one_mul]
      · rw [map_mul, hfe0 u hu, zero_mul, evF_sgT_ne hu]
    · funext i
      show ψ (((h⁻¹).1 *ᵥ fun j => evF D.host.E v (sgT D.host.E v ((h.1 *ᵥ fun i => ψ.symm (w i)) j))) i) = w i
      simp only [evF_sgT_self]
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact ψ.apply_symm_apply _
  have hmem : ∀ z : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E,
      (∀ i, fe * z i = z i) → (z ∈ Formalism.L2.NTheta.LamHat V ↔ ∀ i, Valued.v (X z i) ≤ 1) := by
    intro z hz
    show z ∈ GlobalTheory.PlaceComp.lamHat D.host.F V ↔ _
    rw [mem_lamHat_iff]
    constructor
    · intro hl i
      have := ((hfr _).1 (hl v)) i
      rw [mem_ordAt_iff, hψO] at this
      exact this
    · intro hl w
      by_cases hw : w = v
      · subst hw
        refine (hfr _).2 fun i => ?_
        rw [mem_ordAt_iff, hψO]
        exact hl i
      · have : (fun i => evF D.host.E w (z i)) = 0 := funext fun i => supp0 z hz w hw i
        rw [this]
        exact zero_mem _

  have hback : ∀ x : GL (Fin V.rank) (P.adicCompletion D.host.E),
      Formalism.UG.bc ψ' (Formalism.UG.bc (ψ.symm : P.adicCompletion D.host.E →+* LocAlg v) x) = x :=
    fun x => Units.ext (Matrix.ext fun i j => ψ.apply_symm_apply _)
  have hO : ∀ z, z ∈ ordAt D.host.E v ↔ ψ' z ∈ Formalism.UG.Ov D.host.E P := fun z =>
    (mem_ordAt_iff v z).trans ((hψO z).trans (P.mem_adicCompletionIntegers (K := D.host.E)).symm)
  have hlift : ∀ U : GL (Fin V.rank) (P.adicCompletion D.host.E), U ∈ Formalism.UG.UJ σ 1 →
      (∀ i j, Valued.v (U.1 i j) ≤ 1) → (∀ i j, Valued.v ((U⁻¹).1 i j) ≤ 1) →
      ∃ g : GA D V, g ∈ KsphC V ∅ ∧ SuppF V e g ∧ ∀ z, X (finMat D.sp.cm.sig V.gram g *ᵥ z) = U.1 *ᵥ X z := by
    intro U hU i1 i2
    have h1 := GlobalTheory.InertDoubleCoset.bc_mem_UJ_one (σ' := locConj v) (ψ.symm : P.adicCompletion D.host.E →+* LocAlg v)
      (fun z => ψ.injective (by
        rw [hψσ]
        exact (ψ.apply_symm_apply _).trans (congrArg σ (ψ.apply_symm_apply _).symm))) hU
    obtain ⟨k, hk, ek⟩ := s3 _ (GlobalTheory.InertDoubleCoset.conj_mem_UJ _ (GlobalTheory.InertDoubleCoset.inv_frame _ hon) h1)
    have hk1 := (s1 k).1 hk
    have hconj : h⁻¹ * locMat D.sp.cm V v k * h = Formalism.UG.bc (ψ.symm : P.adicCompletion D.host.E →+* LocAlg v) U := by
      rw [ek]; group
    have hst : Stab D.sp.cm V k := by
      rw [GlobalTheory.T.stabilises_completedLattice_iff_localMatrix_integral _ D.host.E D.sp.cm V v h hfr k hk1.2, hconj,
        GlobalTheory.InertDoubleCoset.bc_mem_range_iff ψ' hO, hback, GlobalTheory.InertDoubleCoset.mem_range_iff]
      refine ⟨fun i j => (P.mem_adicCompletionIntegers (K := D.host.E)).2 (i1 i j),
        fun i j => (P.mem_adicCompletionIntegers (K := D.host.E)).2 (i2 i j)⟩
    refine ⟨k, (GlobalTheory.InertDoubleCoset.mem_KsphC_iff V k).2 ⟨hk1.1, hst⟩, hk, fun z => ?_⟩
    rw [coord_mulVec]
    congr 1
    have : (h⁻¹).1 * (finMat D.sp.cm.sig V.gram k).map (evF D.host.E v) * h.1 =
        (Formalism.UG.bc (ψ.symm : P.adicCompletion D.host.E →+* LocAlg v) U).1 := by
      rw [← hconj, ← locMat_val]; rfl
    rw [this]
    exact congrArg Units.val (hback U)

  have hsupM : ∀ z ∈ M, ∀ i, fe * z i = z i := fun z hz i => congrFun (hMe z hz) i
  have hint : ∀ a : P.adicCompletion D.host.E, Valued.v a ≤ 1 → ∃ t ∈ intAE D, ψ' (evF D.host.E v t) = a := by
    intro a ha
    have h0 : ψ.symm a ∈ ordAt D.host.E v := (mem_ordAt_iff v _).2 ((hψO _).2 (by rwa [ψ.apply_symm_apply]))
    obtain ⟨t, ht, et⟩ := GlobalTheory.T.localOrderCompletion_surjective_from_integralAdeles D.host.F D.host.E v _ h0
    exact ⟨t, ht, by show ψ (evF D.host.E v t) = a; rw [et]; exact ψ.apply_symm_apply a⟩
  have hinc : ∀ x : D.host.E, ψ' (evF D.host.E v (finPart D (incA D x))) = algebraMap D.host.E _ x := fun x => by
    show ψ _ = _
    rw [show finPart D (incA D x) = finP D.host.F D.host.E (inclR (AF D.host.F) x) from rfl, evF_finP_incl]
    exact hψE x
  let L : AddSubgroup (Fin V.rank → P.adicCompletion D.host.E) := M.map X
  have hLmem : ∀ z, (∀ i, fe * z i = z i) → (X z ∈ L ↔ z ∈ M) := fun z hz =>
    ⟨fun ⟨z', hz', e0⟩ => (hinj z' z (hsupM z' hz') hz e0) ▸ hz', fun hzM => ⟨z, hzM, rfl⟩⟩
  have hsmul : ∀ (t : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) (z : Fin V.rank → _),
      (∀ i, fe * z i = z i) → ∀ i, fe * (t * z i) = t * z i := fun t z hz i => by
    rw [mul_left_comm, hz i]
  obtain ⟨N, hNpos, hN1, hN2⟩ := hN
  have hNc : ψ' (evF D.host.E v ((N : ℕ) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) =
      ((N : ℕ) : P.adicCompletion D.host.E) := by
    rw [map_natCast, map_natCast]
  have hN0 : ((N : ℕ) : P.adicCompletion D.host.E) ≠ 0 := by
    rw [← map_natCast (algebraMap D.host.E (P.adicCompletion D.host.E))]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hNpos.ne')
  have hyv : Valued.v (algebraMap D.host.E (P.adicCompletion D.host.E) (y : D.host.E)) = WithZero.exp (-1 : ℤ) := by
    rw [GlobalTheory.Idele.valued_algebraMap, ← GlobalTheory.UnramCompletion.intValuation_eq_of_notMem_sq P hy1 hy2]
    exact HeightOneSpectrum.valuation_of_algebraMap P y
  obtain ⟨k, hk⟩ := GlobalTheory.T.stable_lattice_eq_zpow_std_inert_completion D.host.E P σ hσσ hσv hσx _ hyv V.rank L _ hN0
    (by
      rintro a ha _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht, et⟩ := hint a ha
      refine ⟨fun i => t * z i, hMa t ht z hz, ?_⟩
      show X (fun i => t * z i) = a • X z
      rw [coord_mul]
      funext i
      rw [et]; rfl)
    (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hsurj w
      have h1 := hN1 z ((hmem z hz).2 hw)
      have h2 : (finPart D e • z) = z := funext hz
      rw [h2] at h1
      refine ⟨_, h1, ?_⟩
      show X (fun i => ((N : ℕ) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) * z i) = _
      rw [coord_mul, hNc]
      rfl)
    (by
      rintro _ ⟨z, hz, rfl⟩ i
      have h1 := (hmem _ (hsmul _ z (hsupM z hz))).1 (hN2 z hz) i
      have h2 : X (fun i => ((N : ℕ) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) * z i) i =
          ((N : ℕ) : P.adicCompletion D.host.E) * X z i := by
        rw [coord_mul, hNc]
      rw [← h2]
      exact h1)
    (by
      rintro U hU i1 i2 _ ⟨z, hz, rfl⟩
      obtain ⟨g, hgK, hgS, hgX⟩ := hlift U hU i1 i2
      exact ⟨_, hG g hgK hgS z hz, hgX z⟩)
  have hy0 : (y : D.host.E) ≠ 0 := GlobalTheory.SphLabelOps.unif_ne_zero (D := D) hy2
  set a := finPart D (incA D ((y : D.host.E) ^ k)) with ha_def
  set b := finPart D (incA D ((y : D.host.E) ^ (-k))) with hb_def
  have hab : a * b = 1 := by
    rw [ha_def, hb_def, ← map_mul, ← map_mul, ← zpow_add₀ hy0, add_neg_cancel, zpow_zero, map_one, map_one]
  have hc : ∀ z : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E, (∀ i, fe * z i = z i) →
      ((a * fe + (1 - fe)) • z) = fun i => a * z i := fun z hz => funext fun i => by
    show (a * fe + (1 - fe)) * z i = a * z i
    calc (a * fe + (1 - fe)) * z i = a * (fe * z i) + (z i - fe * z i) := by ring
      _ = a * z i := by rw [hz i, sub_self, add_zero]
  have hXa : ∀ z : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E, ∀ i,
      X (fun i => a * z i) i = algebraMap D.host.E (P.adicCompletion D.host.E) (y : D.host.E) ^ k * X z i :=
    fun z i => by rw [coord_mul, ha_def, hinc, map_zpow₀]
  refine ⟨a * fe + (1 - fe), ⟨⟨a * fe + (1 - fe), b * fe + (1 - fe), ?_, ?_⟩, rfl⟩, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · linear_combination (a * b - a - b + 1) * hfe + fe * hab
  · linear_combination (a * b - a - b + 1) * hfe + fe * hab
  · refine ⟨hMe z hz, ?_⟩
    rw [hc z (hsupM z hz), hmem _ (hsmul _ z (hsupM z hz))]
    intro i
    rw [hXa]
    exact (hk (X z)).1 ⟨z, hz, rfl⟩ i
  · rintro ⟨hz1, hz2⟩
    have hs : ∀ i, fe * z i = z i := fun i => congrFun hz1 i
    rw [hc z hs, hmem _ (hsmul _ z hs)] at hz2
    exact (hLmem z hs).1 ((hk (X z)).2 fun i => by rw [← hXa]; exact hz2 i)
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} (V : HSp D) (P : Pl D.host.E) (e : Formalism.L2.Theta.AE D), (∃ v ε, IsPlaceIdem D v ε ∧ e = algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) ε) → (∀ x : 𝓞 D.host.E, x ≠ 0 → (x ∈ P.asIdeal ↔ finPart D (e * incA D ((x : D.host.E)⁻¹)) ∉ intAE D)) → ∀ (M : AddSubgroup (Fin V.rank → (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))), (∀ a ∈ intAE D, ∀ z ∈ M, a • z ∈ M) → (∀ z ∈ M, finPart D (e) • z = z) → (∃ N : ℕ, 0 < N ∧ (∀ y ∈ Formalism.L2.NTheta.LamHat V, ((N : ℕ) : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) • (finPart D (e) • y) ∈ M) ∧ ∀ z ∈ M, ((N : ℕ) : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) • z ∈ Formalism.L2.NTheta.LamHat V) → (∀ g : GA D V, g ∈ KsphC V ∅ → SuppF V (e) g → ∀ z ∈ M, (finMat D.sp.cm.sig V.gram g).mulVec z ∈ M) → ∃ c : (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E), IsUnit c ∧ ∀ z, z ∈ M ↔ (finPart D (e) • z = z ∧ c • z ∈ Formalism.L2.NTheta.LamHat V) := by
  first | exact @GlobalTheory.InertLatMult.lattice_eq_mult | exact GlobalTheory.InertLatMult.lattice_eq_mult | (intros; apply GlobalTheory.InertLatMult.lattice_eq_mult <;> assumption)
