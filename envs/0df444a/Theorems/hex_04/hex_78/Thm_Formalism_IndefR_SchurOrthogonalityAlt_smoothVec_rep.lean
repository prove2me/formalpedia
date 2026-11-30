-- Prove2me | Theorems.hex_04.hex_78.Thm_Formalism_IndefR_SchurOrthogonalityAlt_smoothVec_rep
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.smoothVec_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:21:16.060097+00:00
-- url     : https://prove2.me/theorems/04786510-bbff-5891-aaa2-55b3812d941b
-- title:
--   Schur Orthogonality Alt: smooth Vec rep
-- statement:
--   The Schur Orthogonality Alt construction uses the smooth Vec rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L340-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L340-L380

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.SchurOrthogonalityAlt.smoothVec_rep (M : DSModel V S) (τ : D.what₂.Tau) (g : Gt V τ) {w : M.H τ}
    (hw : SmoothVec (lieAt V τ) (M.rep τ) w) : SmoothVec (lieAt V τ) (M.rep τ) (M.rep τ (gm g) w) := by sorry
