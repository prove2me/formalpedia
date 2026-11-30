-- Prove2me | solution 1 for Formalism.L2.DIV.resS_adS_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:01.475529+00:00
-- url     : https://prove2.me/submissions/f51fbe86-fb10-497f-8cf0-c2c1e860be82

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
import Theorems.hex_a2.hex_f9.Thm_Formalism_L2_DIV_adS_oToAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_52.hex_e1.Thm_Formalism_UG_P_csApprox_val_int
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.DIV
theorem _root_.solution (PP : Pl E) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal = PP.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))) (a : intAd F)
    (ha : Valued.v ((a : Af F) v) < 1) : resS F PP (adS F E a) = 0 := by
  obtain ⟨D, hDv, hD⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨r, y, hy, e⟩ := Formalism.UG.P.integral_adele_approximation_holds F D hD (a : Af F) a.2
  have hDval : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) D) < 1 := by
    rw [Formalism.UG.P.csApprox_val_int]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v D).2 hDv
  have hyv : Valued.v (y v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hy v)
  have ev : algebraMap (𝓞 F) (v.adicCompletion F) r =
      (a : Af F) v - algebraMap (𝓞 F) (v.adicCompletion F) D * y v := by
    have := congrArg (fun z : Af F => z v) e
    have h2 : (a : Af F) v = algebraMap (𝓞 F) (v.adicCompletion F) r +
        algebraMap (𝓞 F) (v.adicCompletion F) D * y v := this
    rw [h2]; ring
  have hr : r ∈ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← Formalism.UG.P.csApprox_val_int, ev]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha ?_)
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hDval hyv
  have ea : a = oToAd F r + oToAd F D * ⟨y, hy⟩ := Subtype.ext e
  rw [ea, map_add, map_mul, adS_oToAd, adS_oToAd, map_add, map_mul, resS_oToS, resS_oToS]
  have h1 : Ideal.Quotient.mk PP.asIdeal (algebraMap (𝓞 F) (𝓞 E) r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by rw [hv] at hr; exact hr)
  have h2 : Ideal.Quotient.mk PP.asIdeal (algebraMap (𝓞 F) (𝓞 E) D) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by rw [hv] at hDv; exact hDv)
  rw [h1, h2, zero_mul, add_zero]
end Formalism.L2.DIV
