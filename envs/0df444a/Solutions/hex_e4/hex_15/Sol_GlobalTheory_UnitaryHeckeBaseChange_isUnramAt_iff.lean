-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.isUnramAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:06:48.24764+00:00
-- url     : https://prove2.me/submissions/43f70de1-f93f-4cd4-894e-18720515bc1e

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_finPart_mem_intAE_iff
import Theorems.hex_50.hex_23.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_mul
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_UnitaryHeckeBaseChange_of_isPrimeIdem
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_UnitaryHeckeBaseChange_exists_isPrimeIdem
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnitaryHeckeBaseChange_coe_toIdele
import Theorems.hex_7d.hex_03.Thm_GlobalTheory_UnitaryHeckeBaseChange_ideleEquiv_apply
import Theorems.hex_37.hex_66.Thm_GlobalTheory_UnitaryHeckeBaseChange_localIdele_same
import Theorems.hex_de.hex_81.Thm_GlobalTheory_UnitaryHeckeBaseChange_localIdele_ne
import Theorems.hex_8d.hex_d9.Thm_GlobalTheory_UnitaryHeckeBaseChange_mix_eq_localIdele
import Theorems.hex_a1.hex_e7.Thm_GlobalTheory_UnitaryHeckeBaseChange_toAdele_mix
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (h : IsCMExt F E σ)
include h
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (χ : UnitaryHeckeChar E) (P : HeightOneSpectrum (𝓞 E)) :
    IsUnramAt σ (pull F χ) P ↔ χ.IsUnramifiedAt P := by
  constructor
  · rintro ⟨e, f, hp, hχ⟩ u hu
    obtain ⟨x, hx⟩ := (ideleEquiv h).surjective (localIdele P u)
    rw [ideleEquiv_apply] at hx
    have key : ∀ (x : (AE F E)ˣ) (u : (P.adicCompletion E)ˣ), toIdele F E x = localIdele P u →
        Valued.v (u : P.adicCompletion E) = 1 → finPart F E (x : AE F E) ∈ intAE F E := by
      intro x u hx hu
      rw [finPart_mem_intAE_iff, ← coe_toIdele, hx]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        rw [localIdele_same]
        exact hu.le
      · rw [localIdele_ne hQ]
        exact one_mem _
    have := hχ x ((bijective_toAdele h).1 (by
        rw [toAdele_mix, ← coe_toIdele, hx]
        exact (mix_eq_localIdele (of_isPrimeIdem h hp).1 _ _ (localIdele_same P u)).symm))
      (key x u hx hu) (key x⁻¹ u⁻¹ (by rw [map_inv, map_inv, hx])
        (by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]))
    change χ.toHom (localIdele P u) = 1
    rw [← hx]
    exact this
  · intro hχ
    obtain ⟨e, f, hp⟩ := exists_isPrimeIdem h P
    refine ⟨e, f, hp, fun x hx h1 h2 => ?_⟩
    rw [finPart_mem_intAE_iff] at h1 h2
    have e1 : (toAdele F E x).2 P * (toAdele F E (x⁻¹ : (AE F E)ˣ)).2 P = 1 := by
      rw [← ev_mul, ← RingHom.map_mul, Units.mul_inv, RingHom.map_one]
      rfl
    have e2 := congrArg Valued.v e1
    rw [map_mul, map_one] at e2
    have e3 : toIdele F E x = localIdele P (Units.mkOfMulEqOne _ _ e1) := Units.ext (by
      rw [coe_toIdele]
      conv_lhs => rw [hx, toAdele_mix]
      exact mix_eq_localIdele (of_isPrimeIdem h hp).1 _ _ rfl)
    change χ.toHom (toIdele F E x) = 1
    rw [e3]
    exact hχ _ (eq_one_of_one_le_mul_left (h1 P) (h2 P) e2.ge)
end GlobalTheory.UnitaryHeckeBaseChange
