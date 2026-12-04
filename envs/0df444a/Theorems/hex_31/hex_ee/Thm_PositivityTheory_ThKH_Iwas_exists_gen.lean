-- Prove2me | Theorems.hex_31.hex_ee.Thm_PositivityTheory_ThKH_Iwas_exists_gen
-- name    : PositivityTheory.ThKH.Iwas.exists_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:37:02.668541+00:00
-- url     : https://prove2.me/theorems/31ee700c-8d59-538a-a4ac-4826e32b42cc
-- title:
--   Iwas: exists gen
-- statement:
--   The Iwas construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasFrame.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasFrame.lean#L36-L58

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}

theorem PositivityTheory.ThKH.Iwas.exists_gen (w : HeightOneSpectrum (𝓞 E)) :
    ∃ δ : E, δ ≠ 0 ∧ InD δ ∧ ∀ z, InD z → w.valuation E z ≤ w.valuation E δ := by sorry
