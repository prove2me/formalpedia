-- Prove2me | Theorems.hex_14.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_AvgZero_avg_zero
-- name    : GlobalTheory.CompanionTheory.SW.AvgZero.avg_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:46.921628+00:00
-- url     : https://prove2.me/theorems/14f7eb46-d5ea-5c4f-bba0-49a9196f62fe
-- title:
--   Avg Zero: avg zero
-- statement:
--   The Avg Zero construction uses the avg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalVolumeRankOneIsotropic.lean#L24-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalVolumeRankOneIsotropic.lean#L24-L68

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_4d.hex_d4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormula
import Definitions.hex_3a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactBoundStatement
import Definitions.hex_af.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactLowerBoundStatement
import Definitions.hex_8b.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCoverCountableStatement
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFreeFibreLocalStatement
import Definitions.hex_49.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolumeStatement
import Definitions.hex_37.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScalingStatement
import Definitions.hex_af.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneVolumeBoundStatement
import Definitions.hex_68.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDependentSetNullStatement
import Definitions.hex_f8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingCompactFreeSetStatement
import Definitions.hex_b2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCompactCoverByUnitScalingsStatement
import Definitions.hex_e0.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalCompactCoverByUnitsStatement
import Definitions.hex_4d.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneIsotropic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.AvgZero

theorem GlobalTheory.CompanionTheory.SW.AvgZero.avg_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (h₀ : ∀ a b : Fin 1, σ ((0 : Matrix (Fin 1) (Fin 1) E) b a) = (0 : Matrix (Fin 1) (Fin 1) E) a b), ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → ∀ (m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)), IsGramFibFree (Fv F v) σ J 1 (coordW (Fv F v) b lam 1 M) (coordHerm (Fv F v) σ b lam 1) m → ∀ A : Set (Fin 1 → Fin M → Fv F v ⊗[F] E), IsCompact A → IsOpen A → m (hermOf (Fv F v) σ (0 : Matrix (Fin 1) (Fin 1) E) h₀) A < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (0 : Fv F v), ∀ V : Set (Fv F v), MeasurableSet V → V ⊆ U → |(coordW (Fv F v) b lam 1 M (A ∩ {X | algebraMap F (Fv F v) (1 / 2) * Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (gramR (Fv F v) σ J X 0 0) ∈ V})).toReal - (m (hermOf (Fv F v) σ (0 : Matrix (Fin 1) (Fin 1) E) h₀) A).toReal * (lam V).toReal| ≤ ε * (lam V).toReal := by sorry
