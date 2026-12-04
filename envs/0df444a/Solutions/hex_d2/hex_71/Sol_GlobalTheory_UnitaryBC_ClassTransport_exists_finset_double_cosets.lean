-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.ClassTransport.exists_finset_double_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:12:25.641402+00:00
-- url     : https://prove2.me/submissions/4e93f632-8dee-47db-aa03-f2c0d9b025a3

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Theorems.hex_0e.hex_32.Thm_GlobalTheory_UnitaryBC_ClassTransport_continuous_jF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_4f.hex_a9.Thm_GlobalTheory_AdelicU_isCMExt_of_isCMField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_Mem_ClassFinite_exists_finset_classes
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
noncomputable section
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.ClassTransport
namespace GlobalTheory.UnitaryBC.ClassTransport
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ),
    ∀ L : Subgroup (finU E n), IsOpen (L : Set (finU E n)) → ∃ S : Finset (UA E n), ∀ g : UA E n,
      ∃ γ ∈ ratU E n, ∃ s ∈ S, ∃ k ∈ L, ∃ y ∈ infU E n, g = γ * s * (k : UA E n) * y := by
  classical
  intro E _ _ _ n L hL
  obtain ⟨S, hS⟩ := GlobalTheory.Mem.ClassFinite.exists_finset_classes (maximalRealSubfield E) E
    (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) (GlobalTheory.AdelicU.isCMExt_of_isCMField E) n 1
    (GlobalTheory.AdelicU.isHermND_one _ n) (L.comap (jF E n)) (hL.preimage (continuous_jF n))
  refine ⟨S.image (jU E n), fun g => ?_⟩
  have hg := g.2
  change Formalism.UG.cT (conjAd E) g.1.val * 1 * g.1.val = 1 at hg
  rw [Matrix.mul_one] at hg
  have hgf : Formalism.UG.cT (conjFin (IsCMField.complexConj E).toRingEquiv)
      (Matrix.GeneralLinearGroup.map (pFin E) g.1).val * (Matrix.GeneralLinearGroup.map (pFin E) g.1).val = 1 := by
    have h := congrArg (fun M => M.map (pFin E)) hg
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have hmem : Matrix.GeneralLinearGroup.map (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).symm.toRingHom
      (Matrix.GeneralLinearGroup.map (pFin E) g.1) ∈
      HR (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
        (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) (1 : Matrix (Fin n) (Fin n) E) := by
    change Formalism.UG.cT (sigR (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
        (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E)) _ *
        JR (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) (1 : Matrix (Fin n) (Fin n) E) * _ =
        JR (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) (1 : Matrix (Fin n) (Fin n) E)
    rw [JR, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    refine Matrix.map_injective (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).injective ?_
    change Matrix.map _ (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).toRingHom =
      Matrix.map 1 (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).toRingHom
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hU : Matrix.map ((Matrix.GeneralLinearGroup.map (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).symm.toRingHom)
        (Matrix.GeneralLinearGroup.map (pFin E) g.1)).val (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).toRingHom =
        (Matrix.GeneralLinearGroup.map (pFin E) g.1).val :=
      Matrix.ext fun i j => (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).apply_symm_apply _
    have e : Matrix.map (Formalism.UG.cT (sigR (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
        (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E))
        ((Matrix.GeneralLinearGroup.map (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).symm.toRingHom)
          (Matrix.GeneralLinearGroup.map (pFin E) g.1)).val) (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).toRingHom =
        Formalism.UG.cT (conjFin (IsCMField.complexConj E).toRingEquiv)
          (Matrix.map ((Matrix.GeneralLinearGroup.map (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).symm.toRingHom)
            (Matrix.GeneralLinearGroup.map (pFin E) g.1)).val (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).toRingHom) :=
      Matrix.ext fun i j => finAdEquiv_sigR (E := E) _
    rw [e, hU]
    exact hgf
  let u : HA (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
      (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) (1 : Matrix (Fin n) (Fin n) E) := ⟨_, hmem⟩
  have hu : psi E n u = Matrix.GeneralLinearGroup.map (pFin E) g.1 :=
    Units.ext (Matrix.ext fun i j => (GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E).apply_symm_apply _)
  obtain ⟨γ, s, hs, k, hk, e⟩ := hS u
  obtain ⟨γ0, hγ0, eγ⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 γ.2)
  change Formalism.UG.cT ((IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) : E →+* E) γ0.val * 1 * γ0.val = 1 at hγ0
  rw [Matrix.mul_one] at hγ0
  have hγU : ratGL E n γ0 ∈ UA E n := by
    change Formalism.UG.cT (conjAd E) (γ0.val.map (algebraMap E (Ad E))) * 1 * γ0.val.map (algebraMap E (Ad E)) = 1
    have e1 : Formalism.UG.cT (conjAd E) (γ0.val.map (algebraMap E (Ad E))) =
        (Formalism.UG.cT ((IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) : E →+* E) γ0.val).map
          (algebraMap E (Ad E)) :=
      Matrix.ext fun i j => conjAd_algebraMap _
    rw [e1, Matrix.mul_one, ← Matrix.map_mul, hγ0, Matrix.map_one _ (map_zero _) (map_one _)]
  let γU : UA E n := ⟨_, hγU⟩
  have hP : ∀ x, Matrix.GeneralLinearGroup.map (pFin E) (jU E n x).1 = psi E n x := fun x => pFin_finGL _
  have hPγ : Matrix.GeneralLinearGroup.map (pFin E) γU.1 = psi E n γ.1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    change pFin E (algebraMap E (Ad E) (γ0 i j)) = GlobalTheory.LFun.finAdEquiv (maximalRealSubfield E) E (γ.1.1 i j)
    rw [← eγ]
    exact ((GlobalTheory.LFun.toFinAd_tmul 1 (γ0 i j)).trans (by rw [map_one, one_mul]; rfl)).symm
  have hγR : γU ∈ ratU E n := ⟨γ0, rfl⟩
  have hsS : jU E n s ∈ S.image (jU E n) := Finset.mem_image_of_mem _ hs
  have hkL : jF E n k ∈ L := hk
  have hψ : psi E n (γ • (s * k)) = psi E n γ.1 * psi E n s * psi E n k := by
    change psi E n ((show HA (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
      (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E) (1 : Matrix (Fin n) (Fin n) E) from γ.1) * (s * k)) = _
    rw [map_mul, map_mul, mul_assoc]
  have hy : (γU * jU E n s * (jF E n k : UA E n))⁻¹ * g ∈ infU E n := by
    refine MonoidHom.mem_ker.2 ?_
    rw [map_mul, map_inv, inv_mul_eq_one]
    change Matrix.GeneralLinearGroup.map (pFin E) (γU * jU E n s * jU E n k).1 =
      Matrix.GeneralLinearGroup.map (pFin E) g.1
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hP, hP, hPγ, ← hψ, ← e, hu]
  exact ⟨γU, hγR, jU E n s, hsS, jF E n k, hkL, _, hy, (mul_inv_cancel_left _ g).symm⟩
end GlobalTheory.UnitaryBC.ClassTransport
