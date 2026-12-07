-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.normOne_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:57.095379+00:00
-- url     : https://prove2.me/submissions/9eecaeef-8eb8-4ae5-832f-54888ab94c35

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Theorems.hex_d4.hex_93.Thm_GlobalTheory_ThK_Dbl_cA_cA
import Theorems.hex_d8.hex_7c.Thm_GlobalTheory_ThK_Dbl_finite_badSet
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_ThK_Dbl_splitsFully_of
import Theorems.hex_73.hex_15.Thm_GlobalTheory_ThK_Dbl_cA_eIdele
import Theorems.hex_4d.hex_c3.Thm_GlobalTheory_ThK_Dbl_at_localIdele
import Theorems.hex_a7.hex_86.Thm_GlobalTheory_ThK_Dbl_exists_h90_eq_of_normOne
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_00.hex_14.Thm_GlobalTheory_ThK_Dbl_closed_eq_top
import Theorems.hex_4e.hex_90.Thm_GlobalTheory_UnitaryHeckeBaseChange_cA_cA
import Theorems.hex_29.hex_26.Thm_GlobalTheory_WeilM_mem_normOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.UnitaryHeckeBaseChange (toAdele adeleEquiv cP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (H : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne) (h : IsCMExt F E σ) [IsGalois ℚ E] (T : Finset (Pl F))
    (N : Subgroup (normOne (cA σ))) (hN : IsClosed (N : Set (normOne (cA σ))))
    (h1 : ∀ u : normOne (cA σ), (∃ k : E, k ≠ 0 ∧ ((u.1 : (AE F E)ˣ) : AE F E) = inclR (F := F) (AF F) k) → u ∈ N)
    (h2 : ∀ v ∉ T, SplitsFully E v → ∀ u : normOne (cA σ), At (evFin F v) ((u.1 : AE F E) - 1) → u ∈ N) (u : normOne (cA σ)) :
    u ∈ N := by
  have := h.2.1
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  let p : Neutral.B1.Ideles E →* (AE F E)ˣ := Units.map (adeleEquiv h).symm.toRingHom.toMonoidHom
  have hp : ∀ y, toAdele F E (p y) = y := fun y => (adeleEquiv h).apply_symm_apply _
  have hm : ∀ z, h90 (cA σ) z * Units.map (cA σ : AE F E →* AE F E) z = z := fun z => div_mul_cancel _ _
  have hv : ∀ z, (h90 (cA σ) z : AE F E) * cA σ z = z := fun z => congrArg Units.val (hm z)
  let q : (AE F E)ˣ →* normOne (cA σ) := (h90 (cA σ)).codRestrict _ fun z => mem_normOne.2 (z.isUnit.mul_right_cancel (by
    have := congrArg (cA σ) (hv z)
    rw [map_mul, cA_cA h] at this
    rw [mul_assoc, this, hv, one_mul]))
  have cc : Continuous (cA σ : AE F E → AE F E) := IsModuleTopology.continuous_of_linearMap (cA σ).toLinearMap
  have cq : Continuous q := (continuous_id.div' (Continuous.units_map _ cc)).subtype_mk _
  obtain ⟨z, hz⟩ := exists_h90_eq_of_normOne h u
  have := closed_eq_top H (N.comap (q.comp p))
    (hN.preimage (cq.comp (Continuous.units_map _ (GlobalTheory.UnitaryHeckeBaseChange.continuous_adeleEquiv_symm h))))
    (fun k => h1 _ ⟨k / σ k, div_ne_zero (Units.ne_zero k) ((map_ne_zero σ).2 (Units.ne_zero k)), ?_⟩) ?_ (finite_badSet (E := E) T)
    (fun w hw hn x => h2 _ (fun y => hw (Or.inl y)) (splitsFully_of (not_not.1 fun y => hw (Or.inr y)) hn) _ fun a ha => ?_)
    (Units.map (adeleEquiv h).toRingHom.toMonoidHom z)
  · rw [Subgroup.mem_comap, MonoidHom.comp_apply,
      show p (Units.map (adeleEquiv h).toRingHom.toMonoidHom z) = z from Units.ext ((adeleEquiv h).symm_apply_apply _)] at this
    exact (Subtype.ext hz : q z = u) ▸ this
  · have e : (p (Neutral.B1.diagUnits E k) : AE F E) = inclR (F := F) (AF F) (k : E) :=
      (GlobalTheory.UnitaryHeckeBaseChange.bijective_toAdele h).1 ((hp _).trans (GlobalTheory.UnitaryHeckeBaseChange.toAdele_incA _).symm)
    have k0 : σ (k : E) ≠ 0 := (map_ne_zero σ).2 (Units.ne_zero k)
    have := hv (p (Neutral.B1.diagUnits E k))
    rw [e, show cA σ (inclR (F := F) (AF F) (k : E)) = inclR (F := F) (AF F) (σ k) from rfl] at this
    refine ((IsUnit.mk0 (σ (k : E)) k0).map (inclR (F := F) (AF F))).mul_right_cancel (this.trans ?_)
    rw [← map_mul, div_mul_cancel₀ _ k0]
  · have e := hv (p (GlobalTheory.IdeleCovolume.eIdele E))
    rw [cA_eIdele h (hp _)] at e
    have : q (p (GlobalTheory.IdeleCovolume.eIdele E)) = 1 :=
      Subtype.ext (Units.ext ((Units.isUnit _).mul_right_cancel (e.trans (one_mul _).symm)))
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, this]
    exact one_mem N
  · set y := p (Neutral.B1.localIdele E w x)
    have a1 : a • ((y : AE F E) - 1) = 0 := at_localIdele h w x (hp _) a ha
    have a2 := congrArg (cA σ) a1
    rw [map_smul, map_sub, map_one, map_zero] at a2
    refine ((Units.isUnit y).map (cA σ)).mul_right_cancel ?_
    rw [smul_mul_assoc, sub_mul, zero_mul, one_mul]
    rw [show ((((q.comp p) (Neutral.B1.localIdele E w x)).1 : (AE F E)ˣ) : AE F E) * cA σ y = y from hv y,
      show (y : AE F E) - cA σ y = (y - 1) - (cA σ y - 1) by ring, smul_sub, a1, a2, sub_self]
end GlobalTheory.ThK.Dbl
