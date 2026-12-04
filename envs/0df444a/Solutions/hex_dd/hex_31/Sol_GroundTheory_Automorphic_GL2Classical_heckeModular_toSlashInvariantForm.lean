-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.heckeModular_toSlashInvariantForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:42.577477+00:00
-- url     : https://prove2.me/submissions/45a1dd53-edc1-4369-a849-dd916356b271

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]
open scoped Manifold
variable (k)
variable {k}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    (heckeModular N p k f).toSlashInvariantForm = heckeSlash N p k f.toSlashInvariantForm := rfl
end GroundTheory.Automorphic.GL2Classical
