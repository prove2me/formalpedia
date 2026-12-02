-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phi_logJ
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:41:19.017673+00:00
-- url     : https://prove2.me/submissions/f8b7180e-4cdb-480b-9ce2-012cf8179233

import Theorems.hex_0f.hex_fa.Thm_GroundTheory_PAdicHodge_AdicCompletion_extendRingHom_of
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) (hφ : φ x ∈ pdIdeal K p) :
    phi K p (logJ hx) = logJ hφ  := by
  have key : ∀ y : ACrisZero K p, phi K p (algebraMap (ACrisZero K p) (ACris K p) y) = algebraMap (ACrisZero K p) (ACris K p) (phiZero K p y) := fun y => AdicCompletion.extendRingHom_of _ _ _ _ y
  have hterm : ∀ n, phi K p (logTermJA hx n) = logTermJA hφ n := by
    intro n
    unfold logTermJA
    rw [key]
    congr 1
    apply Subtype.ext
    simp [phiZero, logTermJ, dpowJ, phiAway_dpow]
  have hle : Ideal.span {(p : ACris K p)} ≤ (Ideal.span {(p : ACris K p)}).comap (phi K p) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have h1 := (exists_isAdicSum_logTermJA hx).choose_spec.map (phi K p) hle
  have h2 := (exists_isAdicSum_logTermJA hφ).choose_spec
  have h1' : IsAdicSum (Ideal.span {(p : ACris K p)}) (logTermJA hφ) (phi K p (logJ hx)) := by
    have : (fun n => phi K p (logTermJA hx n)) = logTermJA hφ := funext hterm
    rw [← this]; exact h1
  have hH := (isAdicComplete K p).toIsHausdorff
  have hsub : phi K p (logJ hx) - logJ hφ = 0 := by
    apply hH.haus
    intro k
    obtain ⟨N1, hN1⟩ := h1' k
    obtain ⟨N2, hN2⟩ := h2 k
    have a1 := hN1 (max N1 N2) (le_max_left _ _)
    have a2 := hN2 (max N1 N2) (le_max_right _ _)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have := Ideal.sub_mem _ a1 a2
    convert this using 1
    simp [logJ]
  exact sub_eq_zero.mp hsub

