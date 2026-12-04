-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.coeff_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:43.219912+00:00
-- url     : https://prove2.me/submissions/e7a98074-c7de-40b1-84f9-cafb4d6eb3ae

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Theorems.hex_fc.hex_87.Thm_GroundTheory_Global_DirichletHecke_coe_idealCharacter_primeIdealUnit
import Theorems.hex_79.hex_4c.Thm_GroundTheory_Global_DirichletHecke_dvd_conductor_of_dvd
import Theorems.hex_67.hex_00.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_dvd
import Theorems.hex_9e.hex_f4.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_not_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (heckeCharacter χ).coeff v.asIdeal = χ (prime v) := by
  by_cases hv : prime v ∣ N
  · rw [(heckeCharacter χ).coeff_asIdeal_of_dvd (dvd_conductor_of_dvd χ hχ hv)]
    refine (MulChar.map_nonunit χ fun hu ↦ ?_).symm
    rw [ZMod.isUnit_iff_coprime] at hu
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hu hv
  · rw [(heckeCharacter χ).coeff_asIdeal_of_not_dvd (not_dvd_conductor_of_not_dvd χ hv)]
    exact coe_idealCharacter_primeIdealUnit χ hv
end GroundTheory.Global.DirichletHecke
