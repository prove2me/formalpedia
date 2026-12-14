-- Prove2me | Theorems.hex_28.hex_01.Thm_GlobalTheory_ThetaFibMax_core
-- name    : GlobalTheory.ThetaFibMax.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:09.762635+00:00
-- url     : https://prove2.me/theorems/280150b8-13e0-5437-b441-964d817dfe3b
-- title:
--   Theta Fib Max: core
-- statement:
--   The Theta Fib Max construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaNonvanishing.lean#L420-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaNonvanishing.lean#L420-L550

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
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
open GlobalTheory GlobalTheory.ThetaFibMax
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (PolData B M) N)
variable {B M om N hN}

theorem GlobalTheory.ThetaFibMax.core
    (hstd : ∀ᶠ v in Filter.cofinite, M.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hP1 : ∀ γ ∈ Lines σ Y, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hP2 : ∀ k ∈ KInf σ Y B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (k, 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hP3 : ∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₂ → f₂ = f₁)
    (hP4 : ∀ k ∈ KInf σ W B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      Acts (evI F) (om (1, k)) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) f f₂ → f₂ = f₁)
    (hfin : ∀ P : Submodule ℂ (SInf F (Fin n × Fin d)), ∀ v : Pl F, ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ pureSpan M P,
      om (1, h) Φ ∈ pureSpan M P)
    (hchain : ∃ L : ℕ, ∀ (m : ℕ) (c : Fin m → Submodule ℂ (SInf F (Fin n × Fin d))), StrictMono c →
      (∀ i, GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om (c i)) → m ≤ L)
    (hsum : ∀ P P', GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P → GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P' →
      P ≠ M.Pol B.ψ B.emb → P' ≠ M.Pol B.ψ B.emb → P ⊔ P' ≠ M.Pol B.ψ B.emb)
    (hNm : GlobalTheory.ThetaFac.IsMaxTh B om (PolData B M) N)
    {φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hφ : Good M φ)
    (P : Submodule ℂ (SInf F (Fin n × Fin d))) (hP : GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P)
    (hne : P ≠ M.Pol B.ψ B.emb) : P ≤ N.comap (GlobalTheory.ThetaFacInf.pureL φ) := by sorry
