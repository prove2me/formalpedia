-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_full_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:42:44.878818+00:00
-- url     : https://prove2.me/submissions/699666bf-f3e7-48ca-a174-0c2846b0af4c

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Theorems.hex_df.hex_41.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_dvd_of_forall
import Theorems.hex_0a.hex_0c.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_ofLists_part
import Theorems.hex_6c.hex_54.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_eq_part_mul_shift
import Theorems.hex_d5.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_nonneg
import Theorems.hex_d9.hex_f4.Thm_GroundTheory_PAdicHodge_TeichLift_exists_ann
import Theorems.hex_d9.hex_23.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStates_spec
import Theorems.hex_0a.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStep_spec
import Theorems.hex_b7.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_dvd_iff
import Theorems.hex_86.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_eq
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_97.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_ne_zero
import Theorems.hex_44.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_annHi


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0) :
    ∃ (ls : ℕ → List T.Pt) (hl : ∀ k, ∀ P ∈ ls k, T.ptRad P.1 ≤ annHi ρ0 k) (w : T.RobbaExt ρ0),
      x = (InfProd.ofLists T ρ0 ls (annHi ρ0) annHi_nonneg tendsto_annHi hl).prod * w ∧ w ≠ 0 ∧
      (∀ k, ∀ P ∈ ls k, ∀ hr : T.ptRad P.1 ≤ ρ0, T.ptEval P.2 hr x = 0) ∧
      ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
        T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) w ≠ 0 := by
  set S0 : T.GcdSt ρ0 := ⟨x, x, hx, hx⟩
  have hl : ∀ k, ∀ P ∈ T.gcdRemoved hRE S0 k, T.ptRad P.1 ≤ annHi ρ0 k := fun k P hP =>
    ((T.gcdStep_spec hRE k (T.gcdStates hRE S0 k)).2.2.1 P hP).2
  set D := InfProd.ofLists T ρ0 (T.gcdRemoved hRE S0) (annHi ρ0) annHi_nonneg tendsto_annHi hl
  have hpart : ∀ k, D.part k = T.normProd ρ0 ((List.range k).flatMap (T.gcdRemoved hRE S0)) :=
    fun k => InfProd.ofLists_part T _ _ _ _ _ k
  have hdx : ∀ k, D.part k ∣ x := fun k => by
    rw [hpart, normProd_dvd_iff]; exact ⟨_, (T.gcdStates_spec hRE S0 k).1⟩
  obtain ⟨w, hw⟩ := D.dvd_of_forall hdx
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact hx hw
  refine ⟨T.gcdRemoved hRE S0, hl, w, hw, hw0, ?_, ?_⟩
  · intro k P hP hr
    rw [T.ptEval_eq_zero_iff P.2 hr]
    have hmem : P ∈ (List.range (k + 1)).flatMap (T.gcdRemoved hRE S0) :=
      List.mem_flatMap.2 ⟨k, List.mem_range.2 (Nat.lt_succ_self k), hP⟩
    have hdvd : T.ξExt P.1 ρ0 ∣ T.ptProd ρ0 ((List.range (k + 1)).flatMap (T.gcdRemoved hRE S0)) :=
      List.dvd_prod (List.mem_map.2 ⟨P, hmem, rfl⟩)
    exact dvd_trans hdvd ⟨_, (T.gcdStates_spec hRE S0 (k + 1)).1⟩
  · intro Q hQ h1
    have hs0 := T.ptRad_pos' Q.2
    obtain ⟨k, hk1, hk2⟩ := exists_ann (ρ0 := ρ0) hs0 hQ
    set F := (List.range (k + 1)).flatMap (T.gcdRemoved hRE S0)
    have hQr : T.ptRad Q.1 ≤ ρ0 := hQ.trans (half_le_self ρ0.2.1.le)
    have e : T.ptProd ρ0 F * (T.gcdStates hRE S0 (k + 1)).x =
        T.ptProd ρ0 F * (T.unitProd ρ0 F * (D.shift (k + 1)).prod * w) := by
      rw [← (T.gcdStates_spec hRE S0 (k + 1)).1]
      change x = _
      rw [hw, D.prod_eq_part_mul_shift (k + 1), hpart, normProd_eq]; ring
    have hW' := mul_left_cancel₀ (T.ptProd_ne_zero F) e
    have hX : T.ptEval Q.2 hQr (T.gcdStates hRE S0 (k + 1)).x = 0 := by
      rw [hW', map_mul, h1, mul_zero]
    have hY : T.ptEval Q.2 hQr (T.gcdStates hRE S0 (k + 1)).y = 0 := by
      have : (T.gcdStates hRE S0 (k + 1)).y = (T.gcdStates hRE S0 (k + 1)).x := by
        have h1' := (T.gcdStates_spec hRE S0 (k + 1)).1
        have h2' := (T.gcdStates_spec hRE S0 (k + 1)).2
        exact (mul_left_cancel₀ (T.ptProd_ne_zero F) (h2'.symm.trans h1'))
      rw [this]; exact hX
    exact (T.gcdStep_spec hRE k (T.gcdStates hRE S0 k)).2.2.2 Q ⟨hk1, hk2⟩ ⟨hX, hY⟩
end GroundTheory.PAdicHodge.TeichLift
