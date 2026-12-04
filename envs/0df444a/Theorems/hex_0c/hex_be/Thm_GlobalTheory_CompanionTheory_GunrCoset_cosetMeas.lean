-- Prove2me | Theorems.hex_0c.hex_be.Thm_GlobalTheory_CompanionTheory_GunrCoset_cosetMeas
-- name    : GlobalTheory.CompanionTheory.GunrCoset.cosetMeas
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:10:22.876107+00:00
-- url     : https://prove2.me/theorems/0cbe363f-b598-5373-bfab-0cf161eefb14
-- title:
--   Gunr Coset: coset Meas
-- statement:
--   The Gunr Coset construction uses the coset Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetMeasureFormula.lean#L46-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetMeasureFormula.lean#L46-L63

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetMeasureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrCoset
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GunrCoset.cosetMeas : CosetMeas := by sorry
