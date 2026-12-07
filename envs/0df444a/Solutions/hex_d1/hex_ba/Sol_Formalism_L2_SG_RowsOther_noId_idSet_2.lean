-- Prove2me | solution 2 for Formalism.L2.SG.RowsOther.noId_idSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:13.212561+00:00
-- url     : https://prove2.me/submissions/77df51cf-bbaf-4e4e-97c0-fe8a665b5fa6

import Mathlib
import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsOther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsOther
open Formalism.FourierDecayAlt
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
theorem solution : (noId X).idSet = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
