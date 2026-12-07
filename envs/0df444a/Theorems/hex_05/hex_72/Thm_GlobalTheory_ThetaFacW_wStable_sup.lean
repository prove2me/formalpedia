-- Prove2me | Theorems.hex_05.hex_72.Thm_GlobalTheory_ThetaFacW_wStable_sup
-- name    : GlobalTheory.ThetaFacW.wStable_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:16:42.451026+00:00
-- url     : https://prove2.me/theorems/0572dbc9-3548-5bf2-afe9-aa4682d5189b
-- title:
--   Theta Fac W: w Stable sup
-- statement:
--   The Theta Fac W construction uses the w Stable sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxNotMem.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxNotMem.lean#L61-L83

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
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
open GlobalTheory GlobalTheory.ThetaFacW
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ThetaFacW.wStable_sup (B : Base F E) (om : Rep σ Y W) (D : Submodule ℂ (Fn F n d))
    (hD : ∀ γ ∈ Lines σ W, ∀ Φ ∈ D, ∃ Φ₁ ∈ D, ∀ x, HasDerivAt (fun t : ℝ => om (1, γ (Multiplicative.ofAdd t)) Φ x) (Φ₁ x) 0)
    (N₁ N₂ : Submodule ℂ (Fn F n d)) (h₁ : WStable B om D N₁) (h₂ : WStable B om D N₂) (hN₁ : N₁ ≤ D) (hN₂ : N₂ ≤ D) :
    WStable B om D (N₁ ⊔ N₂) := by sorry
