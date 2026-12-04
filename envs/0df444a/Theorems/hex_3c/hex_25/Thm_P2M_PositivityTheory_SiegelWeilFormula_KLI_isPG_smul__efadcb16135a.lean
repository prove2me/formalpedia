-- Prove2me | Theorems.hex_3c.hex_25.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_isPG_smul__efadcb16135a
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KLI_isPG_smul__efadcb16135a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:06.398837+00:00
-- url     : https://prove2.me/theorems/3c257eb8-3990-53ec-bc17-2f6dce8d5e35
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KLI is PG smul  efadcb16135a: P2 M Positivity Theory Siegel Weil Formula KLI is PG smul  efadcb16135a
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KLI is PG smul  efadcb16135a construction uses the P2 M Positivity Theory Siegel Weil Formula KLI is PG smul  efadcb16135a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/UnitDetOfUnitary.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/UnitDetOfUnitary.lean#L120-L121

import Definitions.hex_f0.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IntegrandMono
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
open Complex MvPolynomial
variable {sg : ℤˣ} {L : LOp m n}

theorem P2M_PositivityTheory_SiegelWeilFormula_KLI_isPG_smul__efadcb16135a {sg : ℤˣ} {d : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} {f : (Fin m → Fin n → ℂ) → ℂ} (c : ℂ)
    (h : IsPG sg d Z f) : IsPG sg d Z (c • f) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KLI».«isPG_smul'» := P2M_PositivityTheory_SiegelWeilFormula_KLI_isPG_smul__efadcb16135a
