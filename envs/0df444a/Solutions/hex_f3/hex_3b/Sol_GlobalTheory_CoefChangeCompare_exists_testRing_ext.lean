-- Prove2me | solution 1 for GlobalTheory.CoefChangeCompare.exists_testRing_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:55:55.106818+00:00
-- url     : https://prove2.me/submissions/97025f7c-e284-48b4-aabe-f71252be8de9

import Mathlib
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_13.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ComplexResidueRing
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_0d.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_FrameRingGlRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c0.hex_ec.Thm_GlobalTheory_ReducedAlg_isReduced_field_tensor
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_reduced_finiteType_iff_testRing
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.CoefChangeCompare
open Formalism.L2.Pj Formalism.L2.PjFree NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing TensorProduct
variable {K K' : Type} [Field K] [Field K'] [CharZero K] [Algebra K K']
namespace GlobalTheory.CoefChangeCompare
theorem _root_.solution (p : TRing K) :
    ∃ (q : TRing K') (α : p.R →+* q.R), (∀ a, α (algebraMap K p.R a) = algebraMap K' q.R (algebraMap K K' a)) ∧
      (∀ (S : Type) [CommRing S] [Algebra K' S] (φ : p.R →+* S),
        (∀ a, φ (algebraMap K p.R a) = algebraMap K' S (algebraMap K K' a)) →
        ∃ β : q.R →ₐ[K'] S, ∀ v, β (α v) = φ v) ∧
      ∀ (m : ℕ) (b : Fin m → K') (v : Fin m → p.R), ∑ i, algebraMap K' q.R (b i) * α (v i) = 0 →
        ∀ lam : K' →ₗ[K] K, ∑ i, lam (b i) • v i = 0 := by
  obtain ⟨hft, hred⟩ := (GlobalTheory.reduced_finiteType_iff_testRing K).2 p
  have hred' : IsReduced (K' ⊗[K] p.R) := GlobalTheory.ReducedAlg.isReduced_field_tensor _ _
  obtain ⟨q, ⟨e⟩⟩ := (GlobalTheory.reduced_finiteType_iff_testRing K').1 (K' ⊗[K] p.R) inferInstance hred'
  refine ⟨q, e.symm.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight (R := K) (A := K') (B := p.R)).toRingHom,
    fun a => ?_, fun S _ _ φ hφ => ?_, fun m b v hv lam => ?_⟩
  · show e.symm (Algebra.TensorProduct.includeRight (algebraMap K p.R a)) = _
    rw [AlgHom.commutes, ← e.symm.commutes]
    rfl
  · letI : Algebra K S := ((algebraMap K' S).comp (algebraMap K K')).toAlgebra
    haveI : IsScalarTower K K' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let φ' : p.R →ₐ[K] S := { φ with commutes' := hφ }
    refine ⟨(Algebra.TensorProduct.lift (Algebra.ofId K' S) φ' (fun _ _ => Commute.all _ _)).comp e.toAlgHom,
      fun v => ?_⟩
    show Algebra.TensorProduct.lift (Algebra.ofId K' S) φ' (fun _ _ => Commute.all _ _)
      (e (e.symm ((1 : K') ⊗ₜ[K] v))) = _
    rw [e.apply_symm_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  · have h1 : ∑ i, b i ⊗ₜ[K] v i = (0 : K' ⊗[K] p.R) := by
      have h2 := congrArg e hv
      rw [map_zero, map_sum] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = e (algebraMap K' q.R (b i) * e.symm ((1 : K') ⊗ₜ[K] v i))
      rw [map_mul, e.commutes, e.apply_symm_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp
    have h3 := congrArg (fun w => TensorProduct.lid K p.R (lam.rTensor p.R w)) h1
    simpa [map_sum] using h3
end GlobalTheory.CoefChangeCompare
