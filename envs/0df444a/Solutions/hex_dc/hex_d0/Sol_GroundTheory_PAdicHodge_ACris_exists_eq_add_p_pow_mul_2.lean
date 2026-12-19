-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_eq_add_p_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:40:38.064842+00:00
-- url     : https://prove2.me/submissions/cd9cb678-9e82-488e-b6d3-889a1e56eace

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_ae.hex_66.Thm_GroundTheory_PAdicHodge_ACris_of_eq_algebraMap
import Theorems.hex_c4.hex_a4.Thm_GroundTheory_PAdicHodge_ACris_span_p_pow_map
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (k : ℕ) (y : ACris K p) :
    ∃ yk : ACrisZero K p, ∃ z : ACris K p,
      y = algebraMap (ACrisZero K p) (ACris K p) yk + (p : ACris K p) ^ k * z := by
  obtain ⟨yk, hyk⟩ := Ideal.Quotient.mk_surjective
    (_root_.AdicCompletion.evalₐ (Ideal.span {(p : ACrisZero K p)}) k y)
  have hker : y - _root_.AdicCompletion.of _ _ yk ∈ Ideal.span {(p : ACris K p)} ^ k := by
    rw [← span_p_pow_map, ← ker_adicCompletion_evalₐ (Submodule.fg_span_singleton _),
      RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    rw [← hyk]
    exact sub_eq_zero.2 (_root_.AdicCompletion.evalₐ_of _ k yk).symm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hker
  obtain ⟨z, hz⟩ := hker
  refine ⟨yk, z, ?_⟩
  rw [← of_eq_algebraMap, mul_comm (_ ^ k) z, hz]
  exact (add_sub_cancel _ _).symm
end GroundTheory.PAdicHodge.ACris
