-- Prove2me | Theorems.hex_42.hex_8e.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_lin_ne
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.lin_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:29:07.535982+00:00
-- url     : https://prove2.me/theorems/428e1418-aad9-421d-9624-02758b442bd4
-- title:
--   Heights On Quotient Lemmas: lin ne
-- statement:
--   The Heights On Quotient Lemmas construction uses the lin ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L94-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L94-L106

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.lin_ne (s : Fin 2 → F) (hs : s ≠ 0) (v : I) (z : P) : (D.σ v (s 0) : ℂ) * z.1 + (D.σ v (s 1) : ℂ) ≠ 0 := by sorry
