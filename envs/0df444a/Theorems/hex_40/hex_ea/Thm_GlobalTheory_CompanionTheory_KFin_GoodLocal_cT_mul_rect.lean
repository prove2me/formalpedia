-- Prove2me | Theorems.hex_40.hex_ea.Thm_GlobalTheory_CompanionTheory_KFin_GoodLocal_cT_mul_rect
-- name    : GlobalTheory.CompanionTheory.KFin.GoodLocal.cT_mul_rect
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:34:09.420937+00:00
-- url     : https://prove2.me/theorems/40ea64f2-5ae6-5d42-8acb-36020c38d360
-- title:
--   Good Local: c T mul rect
-- statement:
--   The Good Local construction uses the c T mul rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeAdaptedBasis.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeAdaptedBasis.lean#L48-L50

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_f2.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeAdaptedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.GoodLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.CompanionTheory.KFin.GoodLocal.cT_mul_rect (s : E →+* E) {a b c : Type} [Fintype b] (P : Matrix a b E) (Q : Matrix b c E) :
    cT s (P * Q) = cT s Q * cT s P := by sorry
