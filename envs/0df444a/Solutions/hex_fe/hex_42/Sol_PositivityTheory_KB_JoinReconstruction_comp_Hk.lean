-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.comp_Hk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:49:14.840486+00:00
-- url     : https://prove2.me/submissions/e589f76c-e2ad-4b79-97f4-ed05e6393814

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_a8.hex_54.Thm_PositivityTheory_KB_JoinReconstruction_mn_map
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_KB_JoinReconstruction_hecke_eq
import Theorems.hex_1a.hex_2b.Thm_PositivityTheory_KB_JoinReconstruction_fr_Hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) (ω : Form (HS L N) k) (u : Fin k → HS L N) :
    (fun x => fr (Hk q ω) x u) = hecke (toK L N) (toP L N) q fun x => fr ω x u := by
  funext x
  rw [fr_Hk, hecke_eq, hecke_eq]
  exact mn_map (Sg q)
    ({ toFun := fun f : HS L N [⋀^Fin k]→L[ℝ] ℝ => f u
       map_add' := fun _ _ => by simp
       map_smul' := fun _ _ => by simp } : (HS L N [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) _
end PositivityTheory.KB.JoinReconstruction
