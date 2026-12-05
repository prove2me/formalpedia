-- Prove2me | Theorems.hex_36.hex_35.Thm_GlobalTheory_RowRegAlg_ralg_of_infG
-- name    : GlobalTheory.RowRegAlg.ralg_of_infG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:41:32.184567+00:00
-- url     : https://prove2.me/theorems/36357461-1d5b-5fc3-9a9c-decd951fb7b4
-- title:
--   Row Reg Alg: ralg of inf G
-- statement:
--   The Row Reg Alg construction uses the ralg of inf G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NodupIntShift.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NodupIntShift.lean#L25-L41

import Mathlib
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcPartsTempered
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_e4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NodupIntShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.RowCuspPar
open GlobalTheory GlobalTheory.RowRegAlg

theorem GlobalTheory.RowRegAlg.ralg_of_infG : ∀ (D : D7) (π : D.naut.CG D.R.r),
    (∀ τ : D.what₂.Tau, D.naut.infG π (embTau D τ) = hcSigma (D.hc τ) ∧
      D.naut.infG π (embTauBar D τ) = (hcSigma (D.hc τ)).map (fun z => -z)) →
    D.naut.ralg π := by sorry
