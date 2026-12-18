-- Prove2me | Theorems.hex_2c.hex_46.Thm_GlobalTheory_T_anisotropic_restricted_tensor
-- name    : GlobalTheory.T.anisotropic_restricted_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:28:05.312649+00:00
-- url     : https://prove2.me/theorems/2c465d10-af70-5534-bf26-d1a423cf061e
-- title:
--   T: anisotropic restricted tensor
-- statement:
--   The T construction uses the anisotropic restricted tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicRestrictedTensorStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicRestrictedTensorStatement.lean#L10-L15

import Mathlib
import Definitions.hex_81.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicRestrictedTensor
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_df.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicRestrictedTensorStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.anisotropic_restricted_tensor : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.q = 0 →
    ∀ (f : SInf F (Fin a' × Fin (a + a'))) (φ φ' : ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ), f ∈ G.M'.Pol B.ψ B.emb →
      (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → φ' B.v₁ ∈ SB _ → (∀ v, v ≠ B.v₁ → φ' v = φ v) →
      φ B.v₁ - φ' B.v₁ ∈ augAt om' B.v₁ → G.M'.I om' (pure f φ') = G.M'.I om' (pure f φ) := by sorry
