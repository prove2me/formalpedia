-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.coe_idealCharacter_primeIdealUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:30.0489+00:00
-- url     : https://prove2.me/submissions/d44c2456-1f62-49cc-badd-4a8eadf2f7c3

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Theorems.hex_e4.hex_bc.Thm_GroundTheory_Global_DirichletHecke_valued_uniformizer
import Theorems.hex_54.hex_ef.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_uniformizer
import Theorems.hex_2e.hex_a8.Thm_GroundTheory_Global_HeckeCharacter_idealCharacter_primeIdealUnit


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
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ¬ prime v ∣ N) :
    ((heckeCharacter χ).idealCharacter
      ⟨primeIdealUnit v, primeIdealUnit_mem_idealsPrimeTo (not_dvd_conductor_of_not_dvd χ hv)⟩ : ℂ) =
      χ (prime v) := by
  rw [(heckeCharacter χ).idealCharacter_primeIdealUnit (not_dvd_conductor_of_not_dvd χ hv)
    (valued_uniformizer v)]
  exact coe_heckeCharacter_uniformizer χ hv
end GroundTheory.Global.DirichletHecke
