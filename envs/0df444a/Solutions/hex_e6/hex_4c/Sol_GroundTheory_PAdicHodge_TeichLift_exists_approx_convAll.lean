-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_approx_convAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:42.543504+00:00
-- url     : https://prove2.me/submissions/6460fba5-a280-47a6-9fd3-9eb0682790a3

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_36.hex_92.Thm_GroundTheory_PAdicHodge_TeichLift_exists_trunc
import Theorems.hex_d7.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_exists_approx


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} (z : T.RobbaExt σ) (r : Set.Ioc (0 : ℝ) σ)
    {ε : ℝ} (hε : 0 < ε) : ∃ d : T.B, ∃ hd : T.ConvAll d, ∀ ρ : Set.Ioc (0 : ℝ) σ,
      (r : ℝ) ≤ ρ → T.extNorm σ ρ (z - T.ofAll d hd σ) ≤ ε := by
  obtain ⟨b, hb⟩ := T.exists_approx z r (half_pos hε)
  obtain ⟨d, hd, hbd⟩ := exists_trunc (T := T) (τ := σ) b.2 (half_pos hε)
  refine ⟨d, hd, fun ρ hρ => ?_⟩
  have e : z - T.ofAll d hd σ = (z - b) + ((b : T.RobbaExt σ) - T.ofAll d hd σ) := by ring
  rw [e]
  refine (T.extNorm_add_le ρ _ _).trans (max_le ((hb ρ hρ).le.trans (by linarith)) ?_)
  rw [ofAll, ← Completion.coe_sub, extNorm_coe]
  exact ((hbd ρ ρ.2.1 ρ.2.2).2).trans (by linarith)
end GroundTheory.PAdicHodge.TeichLift
