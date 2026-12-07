-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.not_dvd_level_of_not_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:19.72078+00:00
-- url     : https://prove2.me/submissions/30c3b2cb-040e-49e0-b198-08ccb738c61a

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_03.hex_7c.Thm_GroundTheory_Global_Quadratic_eq_one_of_mem_inertia
import Theorems.hex_29.hex_d7.Thm_GroundTheory_Global_Quadratic_heckeCharacterOfChar_galChar
import Theorems.hex_56.hex_3d.Thm_GroundTheory_Global_DirichletHecke_dvd_conductor_iff
import Theorems.hex_c3.hex_69.Thm_GroundTheory_Global_IdeleGroup_dvd_conductor_iff
import Theorems.hex_86.hex_1e.Thm_GroundTheory_Global_Quadratic_isPrimitive_kronecker
import Theorems.hex_77.hex_85.Thm_GroundTheory_Global_not_dvd_conductor_heckeCharacterOfChar_iff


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
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K) :
    ¬ prime v ∣ level K := by
  have hall : ∀ σ ∈ (placeAbove (L := K) v).asIdeal.inertia Gal(K/ℚ), galChar K σ = 1 :=
    fun σ hσ ↦ by rw [eq_one_of_mem_inertia K v _ hp h hσ, map_one]
  have hn := (not_dvd_conductor_heckeCharacterOfChar_iff _ v _).2 hall
  rw [heckeCharacterOfChar_galChar] at hn
  exact fun hd ↦ hn ((DirichletHecke.dvd_conductor_iff _ (isPrimitive_kronecker K) v).2 hd)
end GroundTheory.Global.Quadratic
