-- Prove2me | Theorems.hex_37.hex_75.Thm_PositivityTheory_Rg_Ming_NfX_bd_mul
-- name    : PositivityTheory.Rg.Ming.NfX.bd_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:59:34.583641+00:00
-- url     : https://prove2.me/theorems/3775b565-684a-53fa-b14c-18654bd7e44f
-- title:
--   Nf X: bd mul
-- statement:
--   The Nf X construction uses the bd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L217-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L217-L220

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Ming.NfX.bd_mul {a b d : ℕ} {γ δ : ValueGroupWithZero k} {P : Matrix (Fin a) (Fin b) k}
    {Q : Matrix (Fin b) (Fin d) k} (hP : Bd γ P) (hQ : Bd δ Q) : Bd (γ * δ) (P * Q) := by sorry
