-- Prove2me | Theorems.hex_47.hex_84.Thm_Formalism_L2_Th1_GD_EigenLocalizationShapes_pair
-- name    : Formalism.L2.Th1.GD.EigenLocalizationShapes.pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:25:54.092376+00:00
-- url     : https://prove2.me/theorems/47849243-3169-547c-90b9-0d8e86023c5d
-- title:
--   Eigen Localization Shapes: pair
-- statement:
--   The Eigen Localization Shapes construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenFinal.lean#L27-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenFinal.lean#L27-L49

import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal
import Theorems.hex_df.hex_59.Thm_Formalism_ELL_CubeThreeAlt_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4)
open Formalism.L2.Th1.Top (IsLatH phC)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (betaPair)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.GD.EigenLocalizationShapes

theorem Formalism.L2.Th1.GD.EigenLocalizationShapes.pair (hE : EigenFrameE) (hI : IotaOK) {a₀ : ℕ} {b₀ c₀ : ℤ} {dK : ℕ} (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ)
    (hlam : lam ≠ 0) (hcm : CmOK a₀ b₀ c₀ dK) {n : Type} [Fintype n] [DecidableEq n] (h : Matrix n n ℂ)
    (Λ : AddSubgroup (n → ℂ)) (θ : (n → ℂ) → ℂ) (p : ℕ) [Fact p.Prime] (hpd : p ∣ dK) (ι : ℂ ≃+* ℂ_[p])
    (hN : LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι)
    {J : Type} [Fintype J] (v : J → n → ℂ) {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ}
    (A : J → ((Bool × H) × Fin N0 × Fin N1) → ℂ_[p]) (u : H → ℂ_[p])
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (cE s : E ≃+* E) (δ : E)
    (emb : Bool × H → (E →+* ℂ_[p])) (act : 𝓞 E → (n → ℂ) →ₗ[ℂ] (n → ℂ))
    (hF : IsEigenFrame ι (cmL a₀ b₀ dK ha hdK lam hlam) (ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ))) h Λ E cE s δ emb act
      v A u) :
    p = dK ∧ ‖ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ))‖ = ‖(dK : ℂ_[p])‖ ^ (1 / 2 : ℝ) ∧
    ∃ q : ((Bool × H) × Fin N0 × Fin N1) → ((Bool × H) × Fin N0 × Fin N1) → ℂ_[p],
      IsPairFrame (ι : ℂ →+* ℂ_[p]) (cmL a₀ b₀ dK ha hdK lam hlam) h Λ v A u
        (ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ))) q := by sorry
