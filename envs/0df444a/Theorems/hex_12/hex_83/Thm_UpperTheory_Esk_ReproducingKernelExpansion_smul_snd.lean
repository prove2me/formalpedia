-- Prove2me | Theorems.hex_12.hex_83.Thm_UpperTheory_Esk_ReproducingKernelExpansion_smul_snd
-- name    : UpperTheory.Esk.ReproducingKernelExpansion.smul_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:31.04252+00:00
-- url     : https://prove2.me/theorems/1283c689-2248-5925-b092-3d25b87038d1
-- title:
--   Reproducing Kernel Expansion: smul snd
-- statement:
--   The Reproducing Kernel Expansion construction uses the smul snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/E5OfReproducingFormula.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/E5OfReproducingFormula.lean#L40-L42

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_bd.hex_14.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_E5OfReproducingFormula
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingKernelExpansion
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)

theorem UpperTheory.Esk.ReproducingKernelExpansion.smul_snd (γ : PG F) (w : D.Xs) : γ • w = D.act γ.out w := by sorry
