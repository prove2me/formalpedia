-- Prove2me | Theorems.hex_0c.hex_fb.Thm_GlobalTheory_CompanionTheory_RgHeA_CoefHS_memLp_diag
-- name    : GlobalTheory.CompanionTheory.RgHeA.CoefHS.memLp_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:19:17.187201+00:00
-- url     : https://prove2.me/theorems/0cfbb244-e1db-5f57-a873-0b16d2bde1f0
-- title:
--   Coef HS: mem Lp diag
-- statement:
--   The Coef HS construction uses the mem Lp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalDegreeMatrixCoefficientNorm.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalDegreeMatrixCoefficientNorm.lean#L25-L32

import Mathlib
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_2c.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeMatrixCoefficientNorm
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.RgHeA
open scoped InnerProductSpace ComplexConjugate ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA GlobalTheory.CompanionTheory.RgHeA.CoefHS
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  {ν : Measure Γ} {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

theorem GlobalTheory.CompanionTheory.RgHeA.CoefHS.memLp_diag {ρ : Γ → (B →L[ℂ] B)} (hρ : IsU ρ) (v : B)
    (hm : Integrable (fun g => star ⟪v, ρ g v⟫_ℂ) ν) : MemLp (fun g => ⟪v, ρ g v⟫_ℂ) 2 ν := by sorry
