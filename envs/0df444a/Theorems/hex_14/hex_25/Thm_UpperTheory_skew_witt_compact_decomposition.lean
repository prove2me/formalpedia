-- Prove2me | Theorems.hex_14.hex_25.Thm_UpperTheory_skew_witt_compact_decomposition
-- name    : UpperTheory.skew_witt_compact_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:50:23.459382+00:00
-- url     : https://prove2.me/theorems/14256ed6-3ec8-540e-aafa-f6023b7c4c40
-- title:
--   Upper Theory: skew witt compact decomposition
-- statement:
--   The Upper Theory construction uses the skew witt compact decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SkewWittCompactDecomposition.lean#L138-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SkewWittCompactDecomposition.lean#L138-L183

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_ce.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementUnitaryMatrixIdentity
import Definitions.hex_2c.hex_76.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewWittCompactDecomposition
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
open UpperTheory.IwaSkew

theorem UpperTheory.skew_witt_compact_decomposition :
    GlobalTheory.Published.SiegelSetUnitary → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (W : Spc F E n) (r s : ℕ), B.IsGood σ → W.IsSkew σ B r s →
                 ∀ x : Fin n → E, x ≠ 0 → form σ W.J x x = 0 → ∀ γ, IsWitt (σ := σ) (J := W.J) x γ →
                 ∃ C : Set (UA σ W.J), IsCompact C ∧ ∀ g : UA σ W.J, ∃ (p κ : UA σ W.J) (t : (AE F E)ˣ),
                   κ ∈ C ∧ mat p *ᵥ incV F x = t.1 • incV F x ∧ g = p * κ := by sorry
