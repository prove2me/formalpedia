-- Prove2me | Theorems.hex_06.hex_d7.Thm_GlobalTheory_UnitaryDerived_rdV_eq_sum
-- name    : GlobalTheory.UnitaryDerived.rdV_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:02:33.030497+00:00
-- url     : https://prove2.me/theorems/06d7ab04-db1d-5c1b-b6b3-8e08c0f00501
-- title:
--   Unitary Derived: rd V eq sum
-- statement:
--   The Unitary Derived construction uses the rd V eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsDerivedActionFiniteDimUnitaryRep.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsDerivedActionFiniteDimUnitaryRep.lean#L197-L202

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.UnitaryDerived
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
  {σ : Matrix (Fin n) (Fin n) ℂ → B}

theorem GlobalTheory.UnitaryDerived.rdV_eq_sum (hs : SmoothOnGV ε σ) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inG ε Z) :
    RdV Z σ 1 = ∑ a, ∑ b, Z a b • EabV ε a b σ 1 := by sorry
