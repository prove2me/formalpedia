-- Prove2me | Theorems.hex_0e.hex_b6.Thm_PositivityTheory_ThKEnd_Two_span_pair_iff
-- name    : PositivityTheory.ThKEnd.Two.span_pair_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:32.055562+00:00
-- url     : https://prove2.me/theorems/0eb6ffcb-f1e3-5506-b2f3-53d7c4e81677
-- title:
--   Two: span pair iff
-- statement:
--   The Two construction uses the span pair iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/SpanPairIff.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/SpanPairIff.lean#L42-L50

import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Definitions.hex_8b.hex_13.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SpanPairIff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Eis.Conv (halfE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ d₂ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E d₂} {H : Plane E d d₁} {H₁ : Plane E d₁ d₂}

theorem PositivityTheory.ThKEnd.Two.span_pair_iff {x y : Fin d → E} {z : Fin d → AE F E} : z ∈ Submodule.span (AE F E) (incV F '' (Submodule.span E {x, y} : Set (Fin d → E))) ↔
    ∃ a b : AE F E, a • incV F x + b • incV F y = z := by sorry
