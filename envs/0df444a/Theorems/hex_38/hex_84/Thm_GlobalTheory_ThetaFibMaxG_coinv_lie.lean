-- Prove2me | Theorems.hex_38.hex_84.Thm_GlobalTheory_ThetaFibMaxG_coinv_lie
-- name    : GlobalTheory.ThetaFibMaxG.coinv_lie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:23:04.086637+00:00
-- url     : https://prove2.me/theorems/38847f66-1baa-57fa-a1b3-8a16388f7a99
-- title:
--   Theta Fib Max G: coinv lie
-- statement:
--   The Theta Fib Max G construction uses the coinv lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureMemPureSpanG.lean#L261-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureMemPureSpanG.lean#L261-L274

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_ThetaFibMax_coinv_lie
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
open GlobalTheory GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N)
variable {B M om Gd N hN}

theorem GlobalTheory.ThetaFibMaxG.coinv_lie
    (hstd : ∀ᶠ v in Filter.cofinite, M.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hGd : ∀ φ, Gd φ → Good M φ)
    (hP1 : ∀ γ ∈ Lines σ Y, ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin n × Fin d),
      ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁ → f₁ ∈ M.Pol B.ψ B.emb)
    (hNc : GlobalTheory.ThetaFac.CoinvLe B om (DG B M Gd) N)
    {φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hφ : Gd φ)
    (γ) (hγ : γ ∈ Lines σ Y) (f) (hf : f ∈ M.Pol B.ψ B.emb) (f₁ : SInf F (Fin n × Fin d))
    (h : ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), 1)) f f₁) :
    f₁ ∈ M.Pol B.ψ B.emb ∧ pure f₁ φ ∈ N := by sorry
