-- Prove2me | Theorems.hex_3c.hex_14.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_ht_act
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.ht_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:23.248874+00:00
-- url     : https://prove2.me/theorems/3c1498fc-fdfe-4af5-913f-c0eb57a9adc4
-- title:
--   Heights On Quotient Lemmas: ht act
-- statement:
--   The Heights On Quotient Lemmas construction uses the ht act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L54-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L54-L69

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.ht_act (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (γ : GL (Fin 2) F) (z : X I) (x : Gf) :
    D.Ht s (D.act γ z) (D.j γ * x) = D.Ht (s ᵥ* γ.val) z x := by sorry
