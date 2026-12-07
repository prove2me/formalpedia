-- Prove2me | Theorems.hex_2b.hex_a2.Thm_GlobalTheory_T_config_b_theta_descent_identity
-- name    : GlobalTheory.T.config_b_theta_descent_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:42:25.102338+00:00
-- url     : https://prove2.me/theorems/2ba29364-2ee3-5948-820f-f602a4d170ad
-- title:
--   T: config b theta descent identity
-- statement:
--   The T construction uses the config b theta descent identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaDescentIdentityStatement.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaDescentIdentityStatement.lean#L14-L46

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentityStatement
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_b_theta_descent_identity : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∀ (v : Pl F) (t : E →ₐ[F] Fv F v), ∃ (c : GL (Fin (a + (b + 2))) (Fv F v)) (c₁ : GL (Fin (a + b)) (Fv F v)),
        GlobalTheory.KSplit.IsSmU (chrW X.α t) ∧ GlobalTheory.KSplit.IsSmU (chrW X.β t) ∧
        ∀ (eB : Rf.Pi v ≃ₗ[ℂ] GlobalTheory.KSplit.indSp a (b + 2) (chrW X.α t) (chrW X.β t))
          (eS : Rf₁.Pi v ≃ₗ[ℂ] GlobalTheory.KSplit.indSp a b (chrW X.α t) (chrW X.β t)),
          (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
            ∀ φ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), Acts (evFin F v) (om (1, h)) φ φ₁ →
            ∀ g : GL (Fin (a + (b + 2))) (Fv F v), (eB (Rf.p v φ₁) : GL (Fin (a + (b + 2))) (Fv F v) → ℂ) g =
              (eB (Rf.p v φ) : GL (Fin (a + (b + 2))) (Fv F v) → ℂ) (g * GlobalTheory.KSplit.locMat t c h)) →
          (∀ h ∈ UAt σ G₁.W (evFin F v), ∀ φ ∈ SB (Fin a × Fin (a + b) → Fv F v),
            ∀ φ₁ ∈ SB (Fin a × Fin (a + b) → Fv F v), Acts (evFin F v) (om₁ (1, h)) φ φ₁ →
            ∀ g : GL (Fin (a + b)) (Fv F v), (eS (Rf₁.p v φ₁) : GL (Fin (a + b)) (Fv F v) → ℂ) g =
              (eS (Rf₁.p v φ) : GL (Fin (a + b)) (Fv F v) → ℂ) (g * GlobalTheory.KSplit.locMat t c₁ h)) →
          ∀ φ : Rf.Pi v →ₗ[ℂ] Rf₁.Pi v,
            (∀ u ∈ unip σ G.W H', u ∈ UAt σ G.W (evFin F v) → ∀ ψ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
              ∀ ψ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), Acts (evFin F v) (om (1, u)) ψ ψ₁ →
                φ (Rf.p v ψ₁) = φ (Rf.p v ψ)) →
            (∀ (s : (AE F E)ˣ) (h₁ : UA σ G₁.W.J) (m : UA σ G.W.J), IsLevi H' s h₁ m → m ∈ UAt σ G.W (evFin F v) →
              h₁ ∈ UAt σ G₁.W (evFin F v) → ∀ ψ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
              ∀ ψ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), Acts (evFin F v) (om (1, m)) ψ ψ₁ →
              ∀ θ ∈ SB (Fin a × Fin (a + b) → Fv F v), ∀ θ₁ ∈ SB (Fin a × Fin (a + b) → Fv F v),
              Acts (evFin F v) (om₁ (1, h₁)) θ θ₁ → φ (Rf.p v ψ) = Rf₁.p v θ →
                φ (Rf.p v ψ₁) = ((X.β s : ℂ) * (((absE F E s : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ)) • Rf₁.p v θ₁) →
            GlobalTheory.JacLine.IsJacMap a b (chrW X.α t) (chrW X.β t)
              (fun x => (chrW X.β t x : ℂ) * GlobalTheory.SplitFlip.apow x ((a : ℂ) / 2))
              (fun y => (chrW X.β t y : ℂ) * GlobalTheory.SplitFlip.apow y (-(a : ℂ) / 2))
              (eS.toLinearMap ∘ₗ φ ∘ₗ eB.symm.toLinearMap) := by sorry
