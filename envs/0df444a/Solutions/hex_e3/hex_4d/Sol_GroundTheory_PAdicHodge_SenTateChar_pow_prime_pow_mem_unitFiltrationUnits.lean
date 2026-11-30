-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.pow_prime_pow_mem_unitFiltrationUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:41.691145+00:00
-- url     : https://prove2.me/submissions/da1998ba-7638-4532-b166-f33129f51d58

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow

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
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {x : Kˣ} (hx : x ∈ unitFiltrationUnits K 1) (n : ℕ) :
    x ^ p ^ n ∈ unitFiltrationUnits K (n + 1) := by
  have h := nsmul_prime_pow_mem_principalFiltration p
    (u := Additive.ofMul (⟨x, hx⟩ : unitFiltrationUnits K 1))
    (by rw [principalFiltration_zero]; exact AddSubgroup.mem_top _) n
  rw [zero_add, mem_principalFiltration, toMul_nsmul, toMul_ofMul] at h
  rw [mem_unitFiltrationUnits_iff_valBall (by omega)]
  exact_mod_cast h
end GroundTheory.PAdicHodge.SenTateChar
