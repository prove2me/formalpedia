-- Prove2me | Theorems.hex_32.hex_8f.Thm_PositivityTheory_KCo_conjQ_apply
-- name    : PositivityTheory.KCo.conjQ_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:50.879515+00:00
-- url     : https://prove2.me/theorems/328fda64-7386-5494-9d59-cafeefa301a2
-- title:
--   KCo: conj Q apply
-- statement:
--   The KCo construction uses the conj Q apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfFree.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfFree.lean#L28-L28

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.KCo.conjQ_apply (h : IsCMExt F E σ) (x : E) : conjQ h x = σ x := by sorry
