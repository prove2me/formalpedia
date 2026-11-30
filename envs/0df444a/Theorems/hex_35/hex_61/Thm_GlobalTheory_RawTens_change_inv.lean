-- Prove2me | Theorems.hex_35.hex_61.Thm_GlobalTheory_RawTens_change_inv
-- name    : GlobalTheory.RawTens.change_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:34:15.365084+00:00
-- url     : https://prove2.me/theorems/356184e5-1c6f-44d9-9329-bc8ca431f670
-- title:
--   Raw Tens: change inv
-- statement:
--   The Raw Tens construction uses the change inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyCompatible.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyCompatible.lean#L26-L36

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_6f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCapelliIntertwine
import Definitions.hex_62.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyCompatible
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
open GlobalTheory GlobalTheory.RawTens
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem GlobalTheory.RawTens.change_inv (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1) (x : Fin n → M) (c : Fin n) :
    ∑ d, B d c • ∑ e, A e d • x e = x c := by sorry
