-- Prove2me | Theorems.hex_1f.hex_aa.Thm_P2M_PI_OmLocU_fibU__of_7c1d0d1a9c03
-- name    : P2M_PI_OmLocU_fibU__of_7c1d0d1a9c03
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:12.882683+00:00
-- url     : https://prove2.me/theorems/1faa98fa-b9ea-5fb6-a124-03bd17b12660
-- title:
--   P2 M PI Om Loc U fib U  of 7c1d0d1a9c03: P2 M PI Om Loc U fib U  of 7c1d0d1a9c03
-- statement:
--   The P2 M PI Om Loc U fib U  of 7c1d0d1a9c03 construction uses the P2 M PI Om Loc U fib U  of 7c1d0d1a9c03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MemUniformizerHermitianIdeal.lean#L52-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MemUniformizerHermitianIdeal.lean#L52-L208

import Mathlib
import Definitions.hex_c4.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnifExHolds
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_fibU__of_7c1d0d1a9c03 (a : ℕ) (Y : TupV (E := E) v n a) (h1 : LamOC v Λ a) (h2 : HermOC σ v a)
    (h3 : FibHens σ J ψ v Λ a Y) : FibU' σ J ψ v Λ a Y := by sorry

alias «PI».«OmLocU».«fibU'_of» := P2M_PI_OmLocU_fibU__of_7c1d0d1a9c03
