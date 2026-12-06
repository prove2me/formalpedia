-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_thetaField_iota_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:14.382891+00:00
-- url     : https://prove2.me/submissions/077aeccd-c5f1-4db9-aa2c-2c9e8aca510a

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_da.hex_7b.Thm_GroundTheory_PAdicHodge_ACris_thetaField_toBDeRhamPlus
import Theorems.hex_d8.hex_8d.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_of
import Theorems.hex_31.hex_64.Thm_GroundTheory_PAdicHodge_ACris_iota_of
import Theorems.hex_4d.hex_cd.Thm_P2M_GroundTheory_PAdicHodge_ACris_eval__iota_3d791609d947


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
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (y : ACris K p) :
    ∃ a : ACrisZero K p,
      IsPerfectoidField.thetaBDeRhamPlusField p (iota K p y) = thetaAway K p (a : 𝔸) := by
  obtain ⟨a, ha, hae⟩ := Subring.mem_map.1 (embedding₂ K p 1 y).2
  refine ⟨⟨a, ha⟩, ?_⟩
  let B := _root_.AdicCompletion (kerAway K p) 𝔸
  let G : B →+* K := IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
  let ι' : ACris K p →+* B := iota K p
  have hι : ∀ y, _root_.AdicCompletion.evalₐ (kerAway K p) 1 (ι' y) = iotaQ K p 1 y :=
    fun y => evalₐ_iota 1 y
  let b : B := ι' y - ι' (_root_.AdicCompletion.of _ _ ⟨a, ha⟩)
  have h1 : _root_.AdicCompletion.evalₐ (kerAway K p) 1 b = 0 := by
    change _root_.AdicCompletion.evalₐ (kerAway K p) 1
      (ι' y - ι' (_root_.AdicCompletion.of _ _ ⟨a, ha⟩)) = 0
    rw [map_sub, hι, hι, iotaQ_of, sub_eq_zero]
    exact hae.symm
  have h2 : b ∈ (kerAway K p ^ 1).map (algebraMap 𝔸 B) := by
    rw [← ker_adicCompletion_evalₐ (fg_ker_fontaineThetaInvertP ker_eq_span_xiGen) 1,
      RingHom.mem_ker]
    exact h1
  have hle : (kerAway K p ^ 1).map (algebraMap 𝔸 B) ≤ RingHom.ker G := by
    rw [pow_one, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change thetaAway K p x = 0
    rw [thetaAway, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  have h0 : G b = 0 := RingHom.mem_ker.1 (hle h2)
  have h3 : G b = IsPerfectoidField.thetaBDeRhamPlusField p (iota K p y) -
      thetaAway K p a := by
    change IsPerfectoidField.thetaBDeRhamPlusField p
      (iota K p y - iota K p (_root_.AdicCompletion.of _ _ ⟨a, ha⟩)) = _
    rw [map_sub, iota_of, thetaField_toBDeRhamPlus]
  rw [h3, sub_eq_zero] at h0
  exact h0
end GroundTheory.PAdicHodge.ACris
