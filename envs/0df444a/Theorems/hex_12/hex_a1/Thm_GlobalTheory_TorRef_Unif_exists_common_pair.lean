-- Prove2me | Theorems.hex_12.hex_a1.Thm_GlobalTheory_TorRef_Unif_exists_common_pair
-- name    : GlobalTheory.TorRef.Unif.exists_common_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:38:15.309733+00:00
-- url     : https://prove2.me/theorems/12a19356-2322-51dc-8227-35cc84b351bc
-- title:
--   Unif: exists common pair
-- statement:
--   The Unif construction uses the exists common pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformHolds.lean#L24-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformHolds.lean#L24-L49

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_3a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHolds
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPhiDivNsmul
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsSide
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SurjectiveOfFiniteLift
import Definitions.hex_b2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolPull
import Definitions.hex_2e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolOfFiniteSurjective
import Definitions.hex_68.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformHolds
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.Unif

theorem GlobalTheory.TorRef.Unif.exists_common_pair {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l₁ l₂ : Level H} {Xo₁ : Moduli D l₁} {Xo₂ : Moduli D l₂} {c₁ : Coeff l₁} {c₂ : Coeff l₂}
    (Z₁ : GMod Xo₁ c₁) (Z₂ : GMod Xo₂ c₂) {ψ φ : InvFun (𝓞 E)} {k : ℕ} (hψ : IsTwInv H ψ) (hφ : IsTwInv H φ)
    (h₁ : PolRay ψ φ k Z₁) (d₁ : ∀ a b, ∃ BD, IsPhiDiv (comb a ψ b φ) Z₁ BD)
    (h₂ : PolRay ψ φ k Z₂) (d₂ : ∀ a b, ∃ BD, IsPhiDiv (comb a ψ b φ) Z₂ BD) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ (∃ BD, IsPol (comb A ψ B φ) (A * k) Z₁ BD) ∧
      (∃ BD, IsPol (comb A ψ B φ) (A * k) Z₂ BD) := by sorry
