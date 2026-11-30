-- Prove2me | Theorems.hex_35.hex_2f.Thm_GlobalTheory_UnitLemma_UQ_finite_units_mod_sq
-- name    : GlobalTheory.UnitLemma.UQ.finite_units_mod_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:16:27.071147+00:00
-- url     : https://prove2.me/theorems/352fffa7-1113-5153-b536-f871ccb4f37d
-- title:
--   UQ: finite units mod sq
-- statement:
--   The UQ construction uses the finite units mod sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteUnitsModSquaresOfUnramifiedQuadratic.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteUnitsModSquaresOfUnramifiedQuadratic.lean#L10-L16

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsNonarchimedeanLocalField
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma
open GlobalTheory GlobalTheory.UnitLemma

theorem GlobalTheory.UnitLemma.UQ.finite_units_mod_sq : ∀ (K : UQ) (L : Type) [Field L] [Algebra K.E L] [FiniteDimensional K.E L],
    Finite (Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) := by sorry
