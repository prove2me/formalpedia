-- Prove2me | Theorems.hex_1c.hex_1d.Thm_PositivityTheory_UnitaryDecomposition_smT_act
-- name    : PositivityTheory.UnitaryDecomposition.smT_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:03:01.385152+00:00
-- url     : https://prove2.me/theorems/1c1da322-3c6a-56bf-aa31-8dbad93a0eef
-- title:
--   Unitary Decomposition: sm T act
-- statement:
--   The Unitary Decomposition construction uses the sm T act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/FormTSingle.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/FormTSingle.lean#L35-L39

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

theorem PositivityTheory.UnitaryDecomposition.smT_act (hU : IsURepOn (UJset ε) π) (g : UJ ε) {x : Fin m → H} (hx : x ∈ SmT ε π) : actT π (um g) x ∈ SmT ε π := by sorry
