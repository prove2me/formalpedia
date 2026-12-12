-- Prove2me | Theorems.hex_2b.hex_c7.Thm_GlobalTheory_BotInert_closedForm_triv
-- name    : GlobalTheory.BotInert.closedForm_triv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:33:53.123419+00:00
-- url     : https://prove2.me/theorems/2bc7baf2-1f16-5e05-afd9-3b9070401777
-- title:
--   Bot Inert: closed Form triv
-- statement:
--   The Bot Inert construction uses the closed Form triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralOrbitDecomposition.lean#L47-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralOrbitDecomposition.lean#L47-L76

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSelfDualLatticeSplitPlaceDictionary
import Definitions.hex_b7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMem
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_75.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsSphSec
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralOrbitDecomposition
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.BotInert
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables

theorem GlobalTheory.BotInert.closedForm_triv {q : ℕ} (hq : q ≠ 0) (n : ℕ) (s : ℂ) (α : Fin (n / 2) → ℂˣ)
    (hα : ∀ i, (α i : ℂ) = (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ))) :
    closedForm q n (varX q n 1 s) (varY q 1 s) α =
      (∏ j ∈ Finset.range n, (1 - ((q ^ 2 : ℕ) : ℂ) ^ (-(s + (n : ℂ) / 2 - (j : ℂ))))⁻¹) *
        ∏ j ∈ Finset.Icc 1 n, (1 - (-1 : ℂ) ^ (n - j) * (q : ℂ) ^ (-(2 * s + (j : ℂ)))) := by sorry
