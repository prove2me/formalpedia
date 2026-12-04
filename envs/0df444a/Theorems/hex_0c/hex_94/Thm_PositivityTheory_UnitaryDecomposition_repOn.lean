-- Prove2me | Theorems.hex_0c.hex_94.Thm_PositivityTheory_UnitaryDecomposition_repOn
-- name    : PositivityTheory.UnitaryDecomposition.repOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:03:10.921426+00:00
-- url     : https://prove2.me/theorems/0c94a319-9fcb-50ce-9b17-f4f299ed4bf8
-- title:
--   Unitary Decomposition: rep On
-- statement:
--   The Unitary Decomposition construction uses the rep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/FormTSingle.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/FormTSingle.lean#L29-L33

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

theorem PositivityTheory.UnitaryDecomposition.repOn (hU : IsURepOn (UJset ε) π) : RepOn (PI.PhMeasCore.UH (Jm ε)) π := by sorry
