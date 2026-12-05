-- Prove2me | solution 1 for GlobalTheory.T.orthogonal_decomposition_local_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:45:26.401548+00:00
-- url     : https://prove2.me/submissions/27462287-61ea-47b8-a71b-280e07c56167

import Mathlib
import Definitions.hex_8d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerate
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerateStatement
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_decomp_orth_complement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (U : Submodule D.host.E (VS D).V), U ⊓ orth (VS D) U = ⊥ → (∀ x : (VS D).V, ∃ a ∈ orth (VS D) U, ∃ b ∈ U, x = a + b) ∧ ∀ (Z : LocDat D) (p : PlF D) (v : Vp D p), v ∈ Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (U : Set (VS D).V)) → (∀ u ∈ U, LocFacts₂ Z.M p v (baseChange₂ D p u) = 0) → v = 0 := by
  first | exact @GlobalTheory.decomp_orth_complement | exact GlobalTheory.decomp_orth_complement | (intros; apply GlobalTheory.decomp_orth_complement <;> assumption)
