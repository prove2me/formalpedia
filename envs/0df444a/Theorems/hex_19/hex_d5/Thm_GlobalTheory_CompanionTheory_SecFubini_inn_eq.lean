-- Prove2me | Theorems.hex_19.hex_d5.Thm_GlobalTheory_CompanionTheory_SecFubini_inn_eq
-- name    : GlobalTheory.CompanionTheory.SecFubini.inn_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:56.351776+00:00
-- url     : https://prove2.me/theorems/19d5f0cc-c6eb-5fa5-9356-33c7ab86e9cf
-- title:
--   Sec Fubini: inn eq
-- statement:
--   The Sec Fubini construction uses the inn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L128-L138

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SecFubini.inn_eq (Ψ : Sw) (g : GL (Fin 3) ℂ) {H : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hH : H.det ≠ 0) (ht : t ≠ 0) :
    inn Ψ g H t = ∫ y : ℂ, (∫ x : Fin 2 → ℂ,
      Ψ (Matrix.of.symm (H * blk x * (g : Matrix (Fin 3) (Fin 3) ℂ)), Matrix.vecMul ![t, t * y] H⁻¹) *
        psiC (-(1 * x 1))) * psiC (-y) := by sorry
