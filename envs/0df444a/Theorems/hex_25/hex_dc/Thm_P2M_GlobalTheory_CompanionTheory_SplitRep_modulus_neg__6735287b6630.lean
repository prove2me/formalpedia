-- Prove2me | Theorems.hex_25.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630
-- name    : P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:36.313314+00:00
-- url     : https://prove2.me/theorems/25dc260f-0eea-5535-a9f3-c5aba7ef35c8
-- title:
--   P2 M Global Theory Companion Theory Split Rep modulus neg  6735287b6630: P2 M Global Theory Companion Theory Split Rep modulus neg  6735287b6630
-- statement:
--   The P2 M Global Theory Companion Theory Split Rep modulus neg  6735287b6630 construction uses the P2 M Global Theory Companion Theory Split Rep modulus neg  6735287b6630 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitRepresentationHypothesis.lean#L29-L30

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_d2.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSplit_nsg_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRep
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair nsg_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630 (x : F) : modulus (-x) = modulus x := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitRep».«modulus_neg'» := P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630
