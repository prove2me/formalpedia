-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasModel.isTateMeas_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:08.698029+00:00
-- url     : https://prove2.me/submissions/7ba9e766-3c11-4bd8-811a-749ab5240ac7

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EpsMeasFamily
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Theorems.hex_66.hex_ea.Thm_P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8
import Theorems.hex_4a.hex_4b.Thm_GlobalTheory_LocLanglands_MeasModel_cond_eq
import Theorems.hex_5d.hex_b0.Thm_GlobalTheory_LocLanglands_MeasModel_hasExponent_mul_absPow
import Theorems.hex_1c.hex_c2.Thm_GlobalTheory_LocLanglands_MeasModel_sum_shift
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ}
namespace GlobalTheory.LocLanglands.MeasModel
theorem _root_.solution {c : kˣ} (hc : HasConductor ψ c) {t : ℝ} (ht : 0 < t) {e : ℂ} :
    IsTateMeas ψ t χ (((t * Real.sqrt (nabs k c) : ℝ) : ℂ) * e) ↔
      IsTateEps ψ (χ * absPow k ((-(1 / 2) : ℝ) : ℂ)) e := by
  have hs : (0 : ℝ) < t * Real.sqrt (nabs k c) := mul_pos ht (Real.sqrt_pos.2 (nabs_pos' c))
  have key : ∀ S : ℂ, ((t * nabs k c : ℝ) : ℂ) * S =
      ((t * Real.sqrt (nabs k c) : ℝ) : ℂ) * ((Real.sqrt (nabs k c) : ℂ) * S) := fun S => by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_assoc t, Real.mul_self_sqrt (nabs_pos' c).le]
  refine exists_congr fun c' => exists_congr fun a => exists_congr fun R => and_congr_right fun hc' =>
    and_congr (hasExponent_mul_absPow _).symm (and_congr_right fun hR => ?_)
  rw [sum_shift hR, ← cond_eq hc hc', key, mul_right_inj' (Complex.ofReal_ne_zero.2 hs.ne')]
end GlobalTheory.LocLanglands.MeasModel
