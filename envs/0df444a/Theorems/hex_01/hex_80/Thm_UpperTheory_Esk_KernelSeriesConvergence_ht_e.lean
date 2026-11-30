-- Prove2me | Theorems.hex_01.hex_80.Thm_UpperTheory_Esk_KernelSeriesConvergence_ht_e
-- name    : UpperTheory.Esk.KernelSeriesConvergence.ht_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:10.458125+00:00
-- url     : https://prove2.me/theorems/0180a91d-5f9e-4e22-973a-db2767348a25
-- title:
--   Kernel Series Convergence: ht e
-- statement:
--   The Kernel Series Convergence construction uses the ht e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean#L14-L16

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_ae.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSeriesConvergesProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelSeriesConvergence
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]

theorem UpperTheory.Esk.KernelSeriesConvergence.ht_e (D : Dat F I Gf) (z : X I) (x : Gf) :
    D.Ht ![0, 1] z x = (∏ v, |(z v).1.im|) * D.hf ![0, 1] x := by sorry
