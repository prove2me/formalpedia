-- Prove2me | Theorems.hex_0b.hex_c5.Thm_UpperTheory_Esk_KappaPackingLemmas_kap_smul
-- name    : UpperTheory.Esk.KappaPackingLemmas.kap_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:04:58.377614+00:00
-- url     : https://prove2.me/theorems/0bc507c9-3b19-487d-8a7e-daff7c14b60c
-- title:
--   Kappa Packing Lemmas: kap smul
-- statement:
--   The Kappa Packing Lemmas construction uses the kap smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfPack.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfPack.lean#L14-L19

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_be.hex_69.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfPack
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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KappaPackingLemmas
variable {F I Gf : Type} [Field F] [Group Gf]

theorem UpperTheory.Esk.KappaPackingLemmas.kap_smul (hb : B1b) (D : Dat F I Gf) (δ : PG F) (a b : D.Xs) (v : I) :
    kap ((δ • a : D.Xs) v) ((δ • b : D.Xs) v) = kap (a v) (b v) := by sorry
