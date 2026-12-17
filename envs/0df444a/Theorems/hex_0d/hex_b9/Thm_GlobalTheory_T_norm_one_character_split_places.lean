-- Prove2me | Theorems.hex_0d.hex_b9.Thm_GlobalTheory_T_norm_one_character_split_places
-- name    : GlobalTheory.T.norm_one_character_split_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:19:37.228575+00:00
-- url     : https://prove2.me/theorems/0db9d1ae-d55d-5124-9e34-5a6b852fde3f
-- title:
--   T: norm one character split places
-- statement:
--   The T construction uses the norm one character split places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneCharacterSplitPlaces.lean#L133-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneCharacterSplitPlaces.lean#L133-L203

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_30.hex_52.Def_Development_AutomorphicArithmetic_DivisorFrames_EqTopOfFiniteCircleSup
import Definitions.hex_f3.hex_b0.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteAdeleUnitsOpenSubgroupBasis
import Definitions.hex_3d.hex_b5.Def_Development_AutomorphicArithmetic_DivisorFrames_AdeleUnitsPolarCircles
import Definitions.hex_a2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterSplitPlaces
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst

theorem GlobalTheory.T.norm_one_character_split_places : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → IsGalois ℚ E → ∀ (T : Finset (Pl F)) (ψ : GlobalTheory.NormOneIdele.N1 F E σ → ℂ), Continuous ψ →
    (∀ γ z : GlobalTheory.NormOneIdele.N1 F E σ, (∃ e : E, ((γ : (AE F E)ˣ) : AE F E) = inclR (F := F) (AF F) e) → ψ (γ * z) = ψ z) →
    (∀ v : Pl F, v ∉ T → SplitsFully E v → ∀ z k : GlobalTheory.NormOneIdele.N1 F E σ,
      At (evFin F v) (((k : (AE F E)ˣ) : AE F E) - 1) → ψ (z * k) = ψ z) →
    ∀ z z', ψ z = ψ z' := by sorry
