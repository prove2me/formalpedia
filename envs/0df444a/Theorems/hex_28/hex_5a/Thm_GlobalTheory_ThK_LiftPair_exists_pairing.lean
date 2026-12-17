-- Prove2me | Theorems.hex_28.hex_5a.Thm_GlobalTheory_ThK_LiftPair_exists_pairing
-- name    : GlobalTheory.ThK.LiftPair.exists_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:56.505188+00:00
-- url     : https://prove2.me/theorems/285acaa8-3701-51aa-b9af-d063ac5c3e4c
-- title:
--   Lift Pair: exists pairing
-- statement:
--   The Lift Pair construction uses the exists pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensSmul.lean#L43-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensSmul.lean#L43-L212

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_e2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkewStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomainStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensorsStatement
import Definitions.hex_19.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticWeilActionStatement
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensSmul
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_44.hex_89.Thm_GlobalTheory_DoubleCosetAdjoint_exists_pairing
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_34.hex_52.Thm_GlobalTheory_LocSympl_exists_pairing
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftPair
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] GlobalTheory.ThK.LiftPair.locFieldLP'
set_option maxHeartbeats 800000

theorem GlobalTheory.ThK.LiftPair.exists_pairing (hK : GlobalTheory.ThK.KP) (hcm : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) {n m : ℕ}
    (JX : Matrix (Fin n) (Fin n) E) (JY : Matrix (Fin m) (Fin m) E) (hX : ∀ i j, σ (JX j i) = JX i j) (hXd : JX.det ≠ 0)
    (hY : ∀ i j, σ (JY j i) = -JY i j) (hYd : JY.det ≠ 0) (χX χY : Chr F E) (hχX : IsHecke F E χX)
    (hχY : IsHecke F E χY) (f : UA σ JY → ℂ) (hfc : Continuous f) (hfl : ∀ γ ∈ ratU σ JY, ∀ h, f (γ * h) = f h)
    (hfd : ∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖f h‖ * (qht h : ℝ) ^ N ≤ C)
    (hne : ¬ GlobalTheory.ThK.FlagPar.LiftZero ψ JX JY χX χY f) (v : Pl F) (τ : E →ₐ[F] Fv F v) :
    ∃ P : trSpan (liftSk hcm τ JY hY hYd) f →ₗ[ℂ] GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin m) (Fv F v)) →ₗ[ℂ] ℂ,
      P ≠ 0 ∧ ∀ (h : GL (Fin m) (Fv F v)) (u : UA σ JY → ℂ) (hu : u ∈ trSpan (liftSk hcm τ JY hY hYd) f)
        (hu' : rtr (liftSk hcm τ JY hY hYd h) u ∈ trSpan (liftSk hcm τ JY hY hYd) f)
        (Φ Φ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin m) (Fv F v))),
        (∀ X, (Φ' : Matrix (Fin n) (Fin m) (Fv F v) → ℂ) X =
          ((chrW χX τ (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) *
          ((GlobalTheory.SplitWeil.nabs (Fv F v) (Matrix.GeneralLinearGroup.det h) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (Φ : Matrix (Fin n) (Fin m) (Fv F v) → ℂ)
            (X * ((h⁻¹ : GL (Fin m) (Fv F v)) : Matrix (Fin m) (Fin m) (Fv F v))ᵀ)) →
        P ⟨rtr (liftSk hcm τ JY hY hYd h) u, hu'⟩ Φ' = P ⟨u, hu⟩ Φ := by sorry
