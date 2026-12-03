-- Prove2me | solution 1 for Formalism.L2.DIV.exists_selector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:56.666246+00:00
-- url     : https://prove2.me/submissions/743e6a13-2f81-443c-b4d3-4c91e7f39c4b

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_1e.hex_41.Thm_Formalism_L2_DIV_resS_idemAd_neg
import Theorems.hex_02.hex_0c.Thm_Formalism_L2_DIV_resS_idemAd_pos
import Theorems.hex_d5.hex_57.Thm_Formalism_L2_DIV_crtPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (T : Finset (Pl E)) :
    ∃ c : intAf F E, (∀ QQ ∈ T, resS F QQ c = 1) ∧ ∀ QQ : Pl E, QQ ∉ T → resS F QQ c = 0 := by
  classical
  set D : ℕ := ∏ PP ∈ T, Ideal.absNorm PP.asIdeal with hDdef
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun PP _ h => PP.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hD0E : (D : 𝓞 E) ≠ 0 := by exact_mod_cast hD0
  have hDT : ∀ PP ∈ T, (D : 𝓞 E) ∈ PP.asIdeal := by
    intro PP hPP
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun PP : Pl E => Ideal.absNorm PP.asIdeal) hPP
    rw [hDdef, hk]
    push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  obtain ⟨c0, hc0⟩ := crtPl (primesOf (D : 𝓞 E)) (fun PP => if PP ∈ T then 1 else 0)
  set P : HeightOneSpectrum (𝓞 F) → Prop := fun v => (D : 𝓞 F) ∈ v.asIdeal with hP
  have hPiff : ∀ QQ : Pl E, P (underPl F QQ) ↔ (D : 𝓞 E) ∈ QQ.asIdeal := by
    intro QQ
    show (D : 𝓞 F) ∈ QQ.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) ↔ _
    rw [Ideal.mem_comap, map_natCast]
  refine ⟨adS F E (idemAd P) * oToS F E c0, ?_, ?_⟩
  · intro QQ hQ
    have h1 := hc0 QQ (mem_primesOf.2 ⟨hD0E, hDT QQ hQ⟩)
    rw [if_pos hQ, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at h1
    rw [map_mul, resS_idemAd_pos QQ (underPl F QQ) rfl ((hPiff QQ).2 (hDT QQ hQ)), resS_oToS, h1, one_mul]
  · intro QQ hQ
    by_cases hDQ : (D : 𝓞 E) ∈ QQ.asIdeal
    · have h1 := hc0 QQ (mem_primesOf.2 ⟨hD0E, hDQ⟩)
      rw [if_neg hQ, sub_zero, ← Ideal.Quotient.eq_zero_iff_mem] at h1
      rw [map_mul, resS_oToS, h1, mul_zero]
    · rw [map_mul, resS_idemAd_neg QQ (underPl F QQ) rfl (fun h => hDQ ((hPiff QQ).1 h)), zero_mul]
end Formalism.L2.DIV
