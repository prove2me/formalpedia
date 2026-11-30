-- Prove2me | Theorems.hex_30.hex_65.Thm_GlobalTheory_PZ_LTExist_main
-- name    : GlobalTheory.PZ.LTExist.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:43.583755+00:00
-- url     : https://prove2.me/theorems/30651784-4815-5212-ad7f-c08cc1695c83
-- title:
--   LTExist: main
-- statement:
--   The LTExist construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L243-L247

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist

theorem GlobalTheory.PZ.LTExist.main :
    (∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Irreducible π →
      ∃ (χ : ↥(GK K) →* (↥K.1)ˣ) (z : ℕ → Om l), GlobalTheory.PZ.LTData K χ π z) ∧
    (∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), ∃ π : ↥(OL K), Irreducible π) := by sorry
