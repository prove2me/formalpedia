-- Prove2me | Theorems.hex_0c.hex_0a.Thm_GlobalTheory_T_config_b_stabilizer_haar_adelic
-- name    : GlobalTheory.T.config_b_stabilizer_haar_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:53.375867+00:00
-- url     : https://prove2.me/theorems/0c0a1a0c-0a0a-5e45-9de2-4bb2ba6f9110
-- title:
--   T: config b stabilizer haar adelic
-- statement:
--   The T construction uses the config b stabilizer haar adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerHaarAdelicStatement.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerHaarAdelicStatement.lean#L12-L25

import Mathlib
import Definitions.hex_b4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarAdelic
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_96.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarAdelicStatement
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
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_b_stabilizer_haar_adelic : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
      ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
      ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ h,
      ∃ (r : ℕ) (g : Fin r → (Fin b × Fin (a + b) → FiniteAdeleRing (𝓞 F) F) → ℂ)
        (f : Fin r → K → (AE F E)ˣ → SchwartzMap (Fin b × Fin (a + b) → mixedEmbedding.mixedSpace F) ℂ),
        (∀ j, g j ∈ SB (Fin b × Fin (a + b) → FiniteAdeleRing (𝓞 F) F)) ∧
        (∀ k l y, e' (G.M'.co.rho B.ψ (shiftB σ H H' l) (om' (k.1, h) Φ')) y * (X.ν l : ℂ) *
            ((absE F E l : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1) = ∑ j, pureA F (f j k l) (g j) y) ∧
        (∀ j (T : SchwartzMap (Fin b × Fin (a + b) → mixedEmbedding.mixedSpace F) ℂ →L[ℂ] ℂ),
          Continuous (fun p : K × (AE F E)ˣ => T (f j p.1 p.2))) ∧
        (∀ j (m n : ℕ), ∃ c : (AE F E)ˣ → ℝ, Continuous c ∧ Integrable c μ ∧ ∀ k l, SchwartzMap.seminorm ℂ m n (f j k l) ≤ c l) := by sorry
