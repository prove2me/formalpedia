-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_pos_le_annNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:16:16.81779+00:00
-- url     : https://prove2.me/submissions/87d19f09-65ca-4b82-a04f-598cbfcd3578

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_66.hex_aa.Thm_GroundTheory_PAdicHodge_TeichLift_annNormR_of_mem
import Theorems.hex_15.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_continuousOn_annNormR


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (v : T.Ann ρ0 σ0) (hv : ∀ r, 0 < T.annNorm ρ0 σ0 r v) :
    ∃ μ > 0, ∀ r, μ ≤ T.annNorm ρ0 σ0 r v := by
  have hK : IsCompact (Set.Icc (σ0 : ℝ) ρ0) := isCompact_Icc
  have hne : (Set.Icc (σ0 : ℝ) ρ0).Nonempty := ⟨σ0, le_rfl, σ0.2.2⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (T.continuousOn_annNormR v)
  refine ⟨T.annNormR v x, ?_, fun r => ?_⟩
  · rw [T.annNormR_of_mem v ⟨x, hx⟩]; exact hv _
  · rw [← T.annNormR_of_mem v r]; exact hmin r.2
end GroundTheory.PAdicHodge.TeichLift
