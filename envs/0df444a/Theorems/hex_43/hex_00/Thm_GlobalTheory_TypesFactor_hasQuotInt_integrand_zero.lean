-- Prove2me | Theorems.hex_43.hex_00.Thm_GlobalTheory_TypesFactor_hasQuotInt_integrand_zero
-- name    : GlobalTheory.TypesFactor.hasQuotInt_integrand_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:36:08.194186+00:00
-- url     : https://prove2.me/theorems/4300714b-defb-59a3-8e20-ef09a8f4e1c1
-- title:
--   Types Factor: has Quot Int integrand zero
-- statement:
--   The Types Factor construction uses the has Quot Int integrand zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleTestVanishing.lean#L163-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleTestVanishing.lean#L163-L205

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_aa.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralTypeTestVanishStatement
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplittingStatement
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.TypesFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TypesFactor.hasQuotInt_integrand_zero (h : IsCMExt F E σ) (hJ : IsHermND σ J) (S : Finset (HeightOneSpectrum (𝓞 F)))
    [DecidableEq S] (v₀ : S) {γ : GRat σ J} (hγ : IsRegSS γ.1.1) (ff : ∀ v, GLoc σ J v → ℂ)
    (hc : ∀ v : S, Continuous (ff v)) (hs : ∀ v : S, HasCompactSupport (ff v)) (μ : Measure (GLoc σ J v₀))
    [μ.IsHaarMeasure] {C : GAd σ J → ℂ} (hC : Continuous C) (hCi : LeftInv (cent (ratEmb σ J γ)) C)
    (P : GLoc σ J v₀ → Prop) (hCP : ∀ g, P g → ∀ y, C (emb σ J v₀ g * y) = C y)
    (hloc : ∀ bf : GLoc σ J v₀ → ℂ, Continuous bf → LeftInv (cent (proj σ J v₀ (ratEmb σ J γ))) bf →
      (∀ g, P g → ∀ x, bf (g * x) = bf x) → ∀ (ds : Measure (cent (proj σ J v₀ (ratEmb σ J γ)))) [ds.IsHaarMeasure],
      quotInt (cent (proj σ J v₀ (ratEmb σ J γ))) ds μ
        (fun a => bf a * ff v₀ (a⁻¹ * proj σ J v₀ (ratEmb σ J γ) * a)) = 0)
    (dg : Measure (∀ v : S, GLoc σ J v)) [dg.IsHaarMeasure]
    (dt : Measure (cent (projAt σ J S (ratEmb σ J γ)))) [dt.IsHaarMeasure] :
    HasQuotInt (cent (projAt σ J S (ratEmb σ J γ))) dt dg
      (fun x => C (embAt σ J S x) * ∏ v : S, ff v ((x v)⁻¹ * proj σ J v (ratEmb σ J γ) * x v)) 0 := by sorry
