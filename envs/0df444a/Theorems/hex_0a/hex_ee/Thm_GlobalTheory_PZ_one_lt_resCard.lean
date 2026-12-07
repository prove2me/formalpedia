-- Prove2me | Theorems.hex_0a.hex_ee.Thm_GlobalTheory_PZ_one_lt_resCard
-- name    : GlobalTheory.PZ.one_lt_resCard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:06.685006+00:00
-- url     : https://prove2.me/theorems/0aeee7b4-ba43-51c6-8c29-a634c4d78b5d
-- title:
--   PZ: one lt res Card
-- statement:
--   The PZ construction uses the one lt res Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateEndomorphismUnique.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateEndomorphismUnique.lean#L18-L20

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.PZ
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)

theorem GlobalTheory.PZ.one_lt_resCard [Finite (IsLocalRing.ResidueField ↥(OL K))] : 1 < resCard K := by sorry
