-- Prove2me | Theorems.hex_46.hex_57.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_zfin_of_thetaSub
-- name    : GlobalTheory.ThK.FiniteLevelDerivatives.zfin_of_thetaSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:07.978512+00:00
-- url     : https://prove2.me/theorems/46571a78-60d0-5026-9231-4f339722b62b
-- title:
--   Finite Level Derivatives: zfin of theta Sub
-- statement:
--   The Finite Level Derivatives construction uses the zfin of theta Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZfinOfThetaSub.lean#L109-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZfinOfThetaSub.lean#L109-L179

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_8b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineFactorAsProductLinesStatement
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProductOfRealLinesStatement
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.FiniteLevelDerivatives.zfin_of_thetaSub (hσ : ∀ x, σ (σ x) = x) (hcm : IsCMExt F E σ) {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
    (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (om : Rep σ X W) {c : E} (hc : c ≠ 0)
    (hr : Module.rank ℂ (M.Pol ψ τ) ≤ Cardinal.aleph0)
    (hL : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ _), StrictMono N → (∀ i, GlobalTheory.Published.ThetaSubInf M ψ τ om (N i)) → m ≤ L)
    (hP1 : ∀ γ ∈ Lines σ X, ∀ f ∈ M.Pol ψ τ, ∀ f₁ : SInf F (Fin n × Fin d),
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁ → f₁ ∈ M.Pol ψ τ)
    (hP2 : ∀ k ∈ KInf σ X τ, ∀ f ∈ M.Pol ψ τ, ∀ f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (k, 1)) f f₁ → f₁ ∈ M.Pol ψ τ)
    (hP3 : ∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol ψ τ, ∃ f₁ ∈ M.Pol ψ τ,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₂ → f₂ = f₁)
    (hP4 : ∀ k ∈ KInf σ W τ, ∀ f ∈ M.Pol ψ τ, ∃ f₁ ∈ M.Pol ψ τ,
      Acts (evI F) (om (1, k)) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) f f₂ → f₂ = f₁)
    (T : SInf F (Fin n × Fin d) →ₗ[ℂ] (GAd σ (c • W.J.map σ) → ℂ))
    (hsm : ∀ f ∈ M.Pol ψ τ, IsSm σ (c • W.J.map σ) (T f))
    (hX1 : ∀ γ ∈ Lines σ X, ∀ f ∈ M.Pol ψ τ, ∀ f₁ ∈ M.Pol ψ τ,
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁ → T f₁ = 0)
    (hX2 : ∀ k ∈ KInf σ X τ, ∀ f ∈ M.Pol ψ τ, ∀ f₁ ∈ M.Pol ψ τ, Acts (evI F) (om (k, 1)) f f₁ → T f₁ = T f)
    (hW1 : ∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol ψ τ, ∀ f₁ ∈ M.Pol ψ τ,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ → ∀ x,
        HasDerivAt (fun t : ℝ => T f (x * toGAd hσ W.J hc (γ (Multiplicative.ofAdd t)))) (T f₁ x) 0)
    (hW2 : ∀ k ∈ KInf σ W τ, ∀ f ∈ M.Pol ψ τ, ∀ f₁ ∈ M.Pol ψ τ, Acts (evI F) (om (1, k)) f f₁ →
      T f₁ = fun x => T f (x * toGAd hσ W.J hc k))
    {f : SInf F (Fin n × Fin d)} (hf : f ∈ M.Pol ψ τ) :
    FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ (c • W.J.map σ) z ∧ u = dop z (T f)}) := by sorry
