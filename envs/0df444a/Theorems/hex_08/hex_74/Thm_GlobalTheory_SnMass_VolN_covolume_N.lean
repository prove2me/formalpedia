-- Prove2me | Theorems.hex_08.hex_74.Thm_GlobalTheory_SnMass_VolN_covolume_N
-- name    : GlobalTheory.SnMass.VolN.covolume_N
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:51:13.891794+00:00
-- url     : https://prove2.me/theorems/0874fb8b-e95e-5c32-9b3e-7a7ecbffb953
-- title:
--   Vol N: covolume N
-- statement:
--   The Vol N construction uses the covolume N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentRadicalRealPoints.lean#L88-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentRadicalRealPoints.lean#L88-L232

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Definitions.hex_5f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueLayeredStrictFundamentalDomainStatement
import Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalDomainMeasureEqStatement
import Definitions.hex_75.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentBlockUpperUnitriangularStatement
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanishStatement
import Definitions.hex_3b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentBlockEntriesMulOfHasFlagDepthAtLeastStatement
import Definitions.hex_eb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReAntidiagonalEntryEqZeroOfFlagDepthStatement
import Definitions.hex_f6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelProductActionMeasurePreservingStatement
import Definitions.hex_e1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureUnipotentTuplesFreeEntryBlocksStatement
import Definitions.hex_2b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentRadicalFormsUnitSubgroupStatement
import Definitions.hex_6d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMemModelUnipotentAtPlaceStatement
import Definitions.hex_b5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelActionIsActionAndFaithfulStatement
import Definitions.hex_87.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEntryMemInverseDifferentLatticeStatement
import Definitions.hex_73.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCornerEntryMemIdealLatticeStatement
import Definitions.hex_80.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLatticeStatement
import Definitions.hex_b2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLatticeStatement
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinatesStatement
import Definitions.hex_57.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiUnipotentModelMeasurableFullMeasureStatement
import Definitions.hex_2f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftEntryStatement
import Definitions.hex_d8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftRowMiddleSpaceIntegralPointStatement
import Definitions.hex_dd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftCornerStatement
import Definitions.hex_a5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftAntidiagonalStatement
import Definitions.hex_9e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowDivLatticeStatement
import Definitions.hex_66.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLatticeStatement
import Definitions.hex_dd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SkewLatticeInverseDifferentPowCovolumeStatement
import Definitions.hex_07.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdealStatement
import Definitions.hex_78.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockCovolumesProdStatement
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentRadicalRealPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN

theorem GlobalTheory.SnMass.VolN.covolume_N : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → IsHermND σ J → GlobalTheory.SgGlob.SelfDual (σ : E →+* E) J Λ → IsFrame (σ : E →+* E) J (algebraMap F E T) P → IsDual (σ : E →+* E) J P f → tupLat (id1 E r) (sideM P f) ≤ Λ → IsModelAt J A → (∀ a, 0 < s a) → Adapted A P f s → AllSome (IsDomN (σ : E →+* E) J Λ P A) fun 𝓓 => Measure.pi (fun _ : InfinitePlace E => haarLie (Nset k r) 1) 𝓓 = ENNReal.ofReal (|(NumberField.discr F : ℝ)| ^ (-(((k : ℝ) + 1) * (r : ℝ) ^ 2) - 4 * ((r : ℝ) ^ 3 - r) / 3 - 3 * (r : ℝ) / 2) * (∏ a : Fin r, s a ^ (4 * (r - (a : ℕ)) + 2 * k)) ^ Fintype.card (InfinitePlace E)) := by sorry
