-- Prove2me | Theorems.hex_42.hex_e3.Thm_GlobalTheory_T_automorphic_linear_combination_const
-- name    : GlobalTheory.T.automorphic_linear_combination_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:07:42.883587+00:00
-- url     : https://prove2.me/theorems/42e32897-e7e4-559c-8aaf-f5f1ee3c2599
-- title:
--   T: automorphic linear combination const
-- statement:
--   The T construction uses the automorphic linear combination const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicLinearCombinationConstStatement.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicLinearCombinationConstStatement.lean#L15-L21

import Mathlib
import Definitions.hex_25.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicLinearCombinationConst
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicLinearCombinationConstStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.automorphic_linear_combination_const : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
      ∀ (K : Subgroup (GAd σ J)) (S : Finset (Fin r)) (φ₁ φ₂ a₁ a₂ : GAd σ J → ℂ) (z : ℂ),
        GlobalTheory.StdPar.IsAutOn σ J X Y ∅ K φ₁ → GlobalTheory.StdPar.IsAutOn σ J X Y ∅ K φ₂ →
        GlobalTheory.StdPar.IsCuspComp σ J X Y S K φ₁ a₁ → GlobalTheory.StdPar.IsCuspComp σ J X Y S K φ₂ a₂ →
        GlobalTheory.StdPar.IsCuspComp σ J X Y S K (fun g => φ₁ g - z * φ₂ g) (fun g => a₁ g - z * a₂ g) := by sorry
