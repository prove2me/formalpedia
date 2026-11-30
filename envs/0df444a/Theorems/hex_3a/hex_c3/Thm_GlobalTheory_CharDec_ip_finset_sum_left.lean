-- Prove2me | Theorems.hex_3a.hex_c3.Thm_GlobalTheory_CharDec_ip_finset_sum_left
-- name    : GlobalTheory.CharDec.ip_finset_sum_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:42:18.439252+00:00
-- url     : https://prove2.me/theorems/3ac3ff92-4eb8-5239-afc6-64adf9a80e37
-- title:
--   Char Dec: ip finset sum left
-- statement:
--   The Char Dec construction uses the ip finset sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterDecompositionAndClassFunctionExpansion.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterDecompositionAndClassFunctionExpansion.lean#L34-L39

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CharDec

theorem GlobalTheory.CharDec.ip_finset_sum_left {G : Type} [Group G] [Fintype G] {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (f : ι → G → ℂ) (γ : G → ℂ) : ip (∑ i ∈ s, c i • f i) γ = ∑ i ∈ s, c i * ip (f i) γ := by sorry
