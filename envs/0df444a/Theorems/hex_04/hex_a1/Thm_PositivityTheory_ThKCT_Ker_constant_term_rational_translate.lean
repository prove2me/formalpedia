-- Prove2me | Theorems.hex_04.hex_a1.Thm_PositivityTheory_ThKCT_Ker_constant_term_rational_translate
-- name    : PositivityTheory.ThKCT.Ker.constant_term_rational_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:16.71857+00:00
-- url     : https://prove2.me/theorems/04a185c1-1d76-5c58-aaf5-5e16e274b43a
-- title:
--   Ker: constant term rational translate
-- statement:
--   The Ker construction uses the constant term rational translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Kernel.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Kernel.lean#L63-L73

import Definitions.hex_da.hex_99.Def_Development_WeilBound_ThetaLifts_SmallCones_ConstantTermRationalUnipotentInvariant
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_ThetaLifts_SmallCones_ContinuousEvI
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_f6.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_Kernel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {H : Plane E n n₁} {H' : Plane E d d₁} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' i₀ i₁ j₀ j₁ : ℕ}
  {μ : Measure (unip σ W H')} {𝓕 : Set (unip σ W H')} {M₁ : Model σ X W₁} {e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁}

theorem PositivityTheory.ThKCT.Ker.constant_term_rational_translate (hW : MixW) (hT : ThetaBasic) (hp : IsPair B M χX χW om r s r' s') (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) {om₁ r₁ s₁}
    (hp₁ : IsPair B M₁ χX χW om₁ r s r₁ s₁) (he : IsEv B M M₁ 1 H'.ι (iso0 n H') e₀) {γ : UA σ X.J} (hγ : γ ∈ ratU σ X.J)
    {x y : Fin n → E} (hx : mat γ *ᵥ incV F x = incV F y) {Φ} (hΦ : Φ ∈ schA F (Fin n × Fin d)) (u : unip σ W H') :
    tm B M om H' e₀ (vecMulVec x H'.y) Φ u = tm B M om H' e₀ (vecMulVec y H'.y) (om (γ, 1) Φ) u := by sorry
