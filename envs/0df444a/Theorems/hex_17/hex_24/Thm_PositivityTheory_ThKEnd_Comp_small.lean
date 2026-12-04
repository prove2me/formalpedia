-- Prove2me | Theorems.hex_17.hex_24.Thm_PositivityTheory_ThKEnd_Comp_small
-- name    : PositivityTheory.ThKEnd.Comp.small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:42.611656+00:00
-- url     : https://prove2.me/theorems/1724f4ae-e502-5fee-bb83-a24c95deb0a9
-- title:
--   Comp: small
-- statement:
--   The Comp construction uses the small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/AlphaZeroOf.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/AlphaZeroOf.lean#L50-L70

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_c2.hex_e5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_AlphaZeroOf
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKEst
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ}

theorem PositivityTheory.ThKEnd.Comp.small (hS : SmallAny) (hM : SoMove) (hZ : EvZero) (hP : TriplePair) (hT : IsTriple B G X om om')
    (hH : H'.IsAdapted σ B G.W W₁ i₀ i₁) {M₁ : Model σ G.V' W₁} {om₁ r₁ s₁}
    (hp₁ : IsPair B M₁ X.α (X.α / X.β) om₁ G.q (a' - G.q) r₁ s₁) (e1 : a + a' - (G.p + G.q) = r₁ + 1) (e2 : G.p + G.q = s₁ + 1)
    {Φ'} (hΦ' : Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) :
    ∃ ya yb, Split2 W₁ H' X (G.M'.I om' Φ') ya yb ∧ ∃ Ψ₁ ∈ PolData B M₁ ⊓ M₁.So B.ψ B.τ₁,
      ∀ h₁ l, IsLevi H' 1 h₁ l → ya l = M₁.I om₁ Ψ₁ h₁ := by sorry
