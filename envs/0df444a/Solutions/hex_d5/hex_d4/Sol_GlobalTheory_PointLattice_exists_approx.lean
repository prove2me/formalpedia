-- Prove2me | solution 1 for GlobalTheory.PointLattice.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:29.278056+00:00
-- url     : https://prove2.me/submissions/f72ed0b8-b31d-4251-b1ee-e2bf557a2264

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_f5.Thm_Formalism_UG_P_adelstab_algebraMap_ne_zero
import Theorems.hex_5c.hex_34.Thm_Formalism_UG_P_adelstab_incl_C
import Theorems.hex_f4.hex_dd.Thm_Formalism_UG_P_csGlob_approx
import Theorems.hex_4d.hex_ea.Thm_Formalism_UG_P_csGlob_intAdApprox
import Theorems.hex_a5.hex_a4.Thm_Formalism_UG_P_levelafC_mul
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointLattice
open Formalism.UG Formalism.UG.P IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.PointLattice
theorem _root_.solution (c : 𝓞 F) (hc : c ≠ 0) (a : 𝒜) :
    ∃ x : E, ∃ w ∈ 𝒮, a = ι x + levelafC E c * w := by
  obtain ⟨d, hd, hda⟩ := levelaf_denom (E := E) a
  obtain ⟨b, t, ht, hbt⟩ := csGlob_approx csGlob_intAdApprox (d * c) (mul_ne_zero hd hc) _ hda
  refine ⟨(algebraMap (𝓞 F) E d)⁻¹ * algebraMap (𝓞 E) E b, t, ht, ?_⟩
  have he : algebraMap (𝓞 F) E d ≠ 0 := adelstab_algebraMap_ne_zero d hd
  have hinv : ι ((algebraMap (𝓞 F) E d)⁻¹) * levelafC E d = 1 := by
    rw [← adelstab_incl_C, ← map_mul, inv_mul_cancel₀ he, map_one]
  have h2 : a = ι ((algebraMap (𝓞 F) E d)⁻¹) * (levelafC E d * a) := by
    rw [← mul_assoc, hinv, one_mul]
  rw [h2, hbt, levelafC_mul, map_mul]
  linear_combination (levelafC E c * t) * hinv
end GlobalTheory.PointLattice
