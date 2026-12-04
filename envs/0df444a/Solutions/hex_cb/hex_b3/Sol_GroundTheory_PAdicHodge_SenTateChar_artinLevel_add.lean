-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.artinLevel_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:55:27.431043+00:00
-- url     : https://prove2.me/submissions/f2008c26-2d84-4e38-955e-91e5d4aea49b

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_f2.hex_cd.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_spec
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_d3.hex_5a.Thm_GroundTheory_PAdicHodge_SenTateChar_artinImage_add_eq_map_pow
import Theorems.hex_7f.hex_df.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_prime_mem_iff
import Theorems.hex_79.hex_14.Thm_GroundTheory_PAdicHodge_SenTateChar_unitsOneAdd_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (hA : ∀ n, artinImage K η n ≠ ⊥) {n e : ℕ}
    (h2 : 2 ≤ artinLevel K η n)
    (hpow : (unitFiltrationUnits K n).map (powMonoidHom p) = unitFiltrationUnits K (n + e)) :
    artinLevel K η (n + e) = artinLevel K η n + 1 := by
  have heq := artinImage_add_eq_map_pow hη hpow
  obtain ⟨hle, a, ha, ha'⟩ := artinLevel_spec (hA n)
  obtain ⟨hle', b, hb, hb'⟩ := artinLevel_spec (hA (n + e))
  apply le_antisymm
  ·
    have hap : a ^ p ∈ artinImage K η (n + e) := by rw [heq]; exact ⟨a, ha, rfl⟩
    have hap' : a ^ p ∉ unitsOneAdd p (artinLevel K η n + 2) := fun h =>
      ha' (((pow_prime_mem_iff h2 (hle ha)).2).1 h)
    by_contra hlt
    push Not at hlt
    exact hap' (unitsOneAdd_antitone (by omega) (hle' hap))
  ·
    have hle2 : artinImage K η (n + e) ≤ unitsOneAdd p (artinLevel K η n + 1) := by
      rw [heq]
      rintro _ ⟨c, hc, rfl⟩
      exact (pow_prime_mem_iff h2 (hle hc)).1
    by_contra hlt
    push Not at hlt
    exact hb' (unitsOneAdd_antitone (by omega) (hle2 hb))
end GroundTheory.PAdicHodge.SenTateChar
