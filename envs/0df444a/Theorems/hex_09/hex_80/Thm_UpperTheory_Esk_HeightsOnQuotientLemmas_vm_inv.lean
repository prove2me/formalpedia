-- Prove2me | Theorems.hex_09.hex_80.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_vm_inv
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.vm_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:11:46.861376+00:00
-- url     : https://prove2.me/theorems/0980b501-6939-464a-b91a-118fc1591d94
-- title:
--   Heights On Quotient Lemmas: vm inv
-- statement:
--   The Heights On Quotient Lemmas construction uses the vm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L218-L223

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.vm_inv (X Y : Fin 2 → F) (δ : GL (Fin 2) F) : X ᵥ* (δ⁻¹ : GL (Fin 2) F).val = Y ↔ X = Y ᵥ* δ.val := by sorry
