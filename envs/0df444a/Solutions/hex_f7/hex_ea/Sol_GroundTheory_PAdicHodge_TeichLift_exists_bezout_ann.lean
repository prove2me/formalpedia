-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_bezout_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:34:48.922272+00:00
-- url     : https://prove2.me/submissions/ee1373fe-6dd2-4f9c-89e5-2b000a3c8ebd

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_db.hex_45.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_eq_zero_iff
import Theorems.hex_50.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_exists_annEval_eq
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one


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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.Ann ρ0 σ0} (hx : T.annEval hξ hr x ≠ 0) :
    ∃ a b : T.Ann ρ0 σ0, a * T.ξAnn ξ + b * x = 1 := by
  obtain ⟨e, he⟩ := T.exists_annEval_eq hξ hr (T.annEval hξ hr x)⁻¹
  have h0 : T.annEval hξ hr (1 - T.coeAnn e * x) = 0 := by
    rw [map_sub, map_one, map_mul, he, inv_mul_cancel₀ hx, sub_self]
  obtain ⟨y, hy⟩ := (T.annEval_eq_zero_iff hξ hr _).1 h0
  exact ⟨y, T.coeAnn e, by linear_combination -hy⟩
end GroundTheory.PAdicHodge.TeichLift
