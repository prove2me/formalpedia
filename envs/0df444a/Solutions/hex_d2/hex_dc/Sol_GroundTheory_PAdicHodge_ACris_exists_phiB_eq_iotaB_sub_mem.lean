-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_phiB_eq_iotaB_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:43:15.082832+00:00
-- url     : https://prove2.me/submissions/2ced3f52-8ec2-4425-bad1-70f3db134d64

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Theorems.hex_b0.hex_88.Thm_GroundTheory_PAdicHodge_ACris_exists_mul_pow_fontaineT_eq
import Theorems.hex_41.hex_53.Thm_GroundTheory_PAdicHodge_ACris_exists_phiB_eq_pow_mul_eq
import Theorems.hex_01.hex_e5.Thm_GroundTheory_PAdicHodge_ACris_exists_phiPlus_eq_pow_iotaPlus_sub_mem
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_aa.hex_e1.Thm_GroundTheory_PAdicHodge_ACris_iotaB_periodTCris
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_64.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_map_pow_mul_eq_of_eq
import Theorems.hex_6e.hex_dd.Thm_GroundTheory_PAdicHodge_ACris_sub_eq_map_of_pow_mul
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 12000000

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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 12000000
theorem solution (z : 𝔹dR) :
    ∃ x : BCris hε, phiB hε x = x ∧ iotaB hε hζ x - z ∈ (algebraMap 𝔹 𝔹dR).range := by
  obtain ⟨n, w, hs⟩ := exists_mul_pow_fontaineT_eq hε hζ z
  obtain ⟨y, hy, hyw⟩ := exists_phiPlus_eq_pow_iotaPlus_sub_mem hε hζ (m := n) (n := n) le_rfl w
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hyw
  obtain ⟨x, hfix, hx⟩ := exists_phiB_eq_pow_mul_eq hε hy
  have hT0 : algebraMap 𝔹 𝔹dR (fontaineT ε hε) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2 (fontaineT_ne_zero hε hζ)
  have hX : algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ n * iotaB hε hζ x =
      algebraMap 𝔹 𝔹dR (iotaPlus ℂ_[p] p y) :=
    map_pow_mul_eq_of_eq (iotaB hε hζ) ((iotaB_periodTCris hε hζ).trans
      (congrArg _ (iota_periodT hε))) hx (iotaB_algebraMap hε hζ y)
  exact ⟨x, hfix, RingHom.mem_range.2 ⟨c, (sub_eq_map_of_pow_mul (algebraMap 𝔹 𝔹dR) hT0 hX hs hc).symm⟩⟩
