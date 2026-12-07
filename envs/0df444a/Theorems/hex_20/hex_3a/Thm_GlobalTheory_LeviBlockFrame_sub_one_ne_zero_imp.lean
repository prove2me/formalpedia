-- Prove2me | Theorems.hex_20.hex_3a.Thm_GlobalTheory_LeviBlockFrame_sub_one_ne_zero_imp
-- name    : GlobalTheory.LeviBlockFrame.sub_one_ne_zero_imp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:38.434094+00:00
-- url     : https://prove2.me/theorems/203acf6d-8a02-5541-b361-824bd684bdde
-- title:
--   Levi Block Frame: sub one ne zero imp
-- statement:
--   The Levi Block Frame construction uses the sub one ne zero imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalEntriesUpper.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalEntriesUpper.lean#L20-L46

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_2e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalEntriesUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.LeviBlockFrame

theorem GlobalTheory.LeviBlockFrame.sub_one_ne_zero_imp (R : Type) [CommRing R] (n i : ℕ) (hi : i + 1 ≤ n) (g : GL (Fin n) R)
    (hg : g ∈ GlobalTheory.SmGL.unipRad R (blockIndex hi)) :
    ∀ l j : Fin n, (g.1 - 1) l j ≠ 0 → (l : ℕ) ≤ i ∧ (l : ℕ) < j := by sorry
