-- Prove2me | Theorems.hex_01.hex_a0.Thm_GlobalTheory_ConeFinSuppUnif_rho_om_fixed
-- name    : GlobalTheory.ConeFinSuppUnif.rho_om_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:48:25.32115+00:00
-- url     : https://prove2.me/theorems/01a05f79-63cf-56e7-ab4d-7891f226ad4d
-- title:
--   Cone Fin Supp Unif: rho om fixed
-- statement:
--   The Cone Fin Supp Unif construction uses the rho om fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBCompactSupport.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBCompactSupport.lean#L21-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_72.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleStabilizer
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBCompactSupport
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_XTermSupp_rho_om_fixed
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeFinSuppUnif
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeFinSuppUnif.rho_om_fixed {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ)
    {χX χW : Chr F E} {om : Rep σ X W} (hom : M.IsWeil ψ χX χW om) {C : Set (UA σ X.J × UA σ W.J)} (hC : IsCompact C)
    (Φ : Fn F n d) (hΦ : Φ ∈ schA F (Fin n × Fin d)) (u : Matrix (Fin n) (Fin d) (AE F E)) :
    ∀ᶠ a in 𝓝 (0 : Af F), ∀ p ∈ C, M.co.rho ψ (pairA F 0 a • u) (om p Φ) = om p Φ := by sorry
