-- Prove2me | Theorems.hex_42.hex_1c.Thm_GlobalTheory_ResidueUnr_norm_algebraMap_padicInt
-- name    : GlobalTheory.ResidueUnr.norm_algebraMap_padicInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:26:30.712472+00:00
-- url     : https://prove2.me/theorems/421c5475-485c-4d61-ad36-db6f43f73a79
-- title:
--   Residue Unr: norm algebra Map padic Int
-- statement:
--   The Residue Unr construction uses the norm algebra Map padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnramifiedNearIntegralComplexPadic.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnramifiedNearIntegralComplexPadic.lean#L18-L20

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_b2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnramifiedNearIntegralComplexPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.ResidueUnr
open Polynomial
local notation "PX" => (Polynomial.X)
local notation "PC" => (Polynomial.C)
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.ResidueUnr.norm_algebraMap_padicInt (z : ℤ_[l]) : ‖algebraMap ℤ_[l] (PadicAlgCl l) z‖ ≤ 1 := by sorry
