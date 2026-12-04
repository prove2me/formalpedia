-- Prove2me | Theorems.hex_3f.hex_26.Thm_PositivityTheory_UnitaryDecomposition_u_mul
-- name    : PositivityTheory.UnitaryDecomposition.u_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:02:51.227436+00:00
-- url     : https://prove2.me/theorems/3f262702-c2e1-5405-93a5-6b203336c9fd
-- title:
--   Unitary Decomposition: u mul
-- statement:
--   The Unitary Decomposition construction uses the u mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/FormTSingle.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/FormTSingle.lean#L18-L20

import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur CompanionTheory.D.Upq.Sm
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}

theorem PositivityTheory.UnitaryDecomposition.u_mul (hU : IsURepOn (UJset ε) π) (g h : UJ ε) (x : H) : π (um (g * h)) x = π (um g) (π (um h) x) := by sorry
