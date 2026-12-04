-- Prove2me | Theorems.hex_0f.hex_af.Thm_PositivityTheory_ThKH_Iwas_at_add
-- name    : PositivityTheory.ThKH.Iwas.at_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:29:07.440142+00:00
-- url     : https://prove2.me/theorems/0faf2ae6-9982-589b-a03e-517ec228d13d
-- title:
--   Iwas: at add
-- statement:
--   The Iwas construction uses the at add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasAd.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/IwasAd.lean#L117-L118

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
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
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable {ι κ μ : Type}
omit [NumberField E]

theorem PositivityTheory.ThKH.Iwas.at_add {X : Type} [AddCommGroup X] [Module (AF F) X] {x y : X} (hx : At (evFin F v) x) (hy : At (evFin F v) y) :
    At (evFin F v) (x + y) := by sorry
