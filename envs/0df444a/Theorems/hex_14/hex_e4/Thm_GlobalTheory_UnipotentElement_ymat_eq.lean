-- Prove2me | Theorems.hex_14.hex_e4.Thm_GlobalTheory_UnipotentElement_ymat_eq
-- name    : GlobalTheory.UnipotentElement.ymat_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:14:23.670672+00:00
-- url     : https://prove2.me/theorems/14e493a5-6c56-5c59-9cf5-841c94f4c32b
-- title:
--   Unipotent Element: ymat eq
-- statement:
--   The Unipotent Element construction uses the ymat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLieUnitaryElementSimpleRoot.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLieUnitaryElementSimpleRoot.lean#L28-L32

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_37.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLieUnitaryElementSimpleRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnipotentElement
open Formalism.HermitianLatticeCounting.ExpansionTerms

theorem GlobalTheory.UnipotentElement.ymat_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (e v : Fin n → ℂ) :
    rankTwoSkewMatrix H e v = vecMulVec e (star v) * H - vecMulVec v (star e) * H := by sorry
