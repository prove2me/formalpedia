-- Prove2me | solution 1 for LevelTowerAlt.mem_span_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:19.792883+00:00
-- url     : https://prove2.me/submissions/02152736-18a3-449d-8307-011e115e843e

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Theorems.hex_b1.hex_66.Thm_LevelTowerAlt_exists_smul_mem_of_mem_span
import Theorems.hex_d4.hex_da.Thm_UpperTheory_Reformulated_B_Qo3_exists_smul_mem_of_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
namespace LevelTowerAlt
theorem _root_.solution {x : V} (hx : x ∈ A.Λ) (h : x ∈ Submodule.span L (A.I : Set V)) :
    x ∈ Submodule.span (𝓞 L) (A.I : Set V) := by
  obtain ⟨c, hc, h1⟩ := exists_smul_mem_of_mem_span (Submodule.span (𝓞 L) (A.I : Set V))
    (fun y hy => Submodule.subset_span hy) h
  have h2 := (A.ker (c • ⟨x, hx⟩)).2 h1
  rw [map_smul] at h2
  exact (A.ker ⟨x, hx⟩).1 ((smul_eq_zero.1 h2).resolve_left hc)
end LevelTowerAlt
