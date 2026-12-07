-- Prove2me | Theorems.hex_46.hex_f5.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRWK_chi_mul_phiS
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitRWK.chi_mul_phiS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:30.902399+00:00
-- url     : https://prove2.me/theorems/46f5819a-6408-5c98-b652-5c7bde60d253
-- title:
--   Split RWK: chi mul phi S
-- statement:
--   The Split RWK construction uses the chi mul phi S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilMaxCompactFixedVector.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilMaxCompactFixedVector.lean#L43-L50

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_db.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilMaxCompactFixedVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRWK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SphTheta.SplitRWK.chi_mul_phiS (hχ : IsStd χ) {t : F} (ht : t ∈ 𝒪[F]) (z : F × F) :
    (χ (t * (z.1 * z.2)) : ℂ) * phiS z = phiS z := by sorry
