-- Prove2me | Theorems.hex_21.hex_65.Thm_GlobalTheory_ResidueCharacterDense_psi_eq
-- name    : GlobalTheory.ResidueCharacterDense.psi_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:26:21.788174+00:00
-- url     : https://prove2.me/theorems/21656dde-a30c-4e7c-a9a3-9b2ee1b31390
-- title:
--   Residue Character Dense: psi eq
-- statement:
--   The Residue Character Dense construction uses the psi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/T2SpaceIsNonarchimedeanLocalFieldSingleBlock.lean#L318-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/T2SpaceIsNonarchimedeanLocalFieldSingleBlock.lean#L318-L332

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_92.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceIsNonarchimedeanLocalFieldSingleBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ResidueCharacterDense
open Formalism.MainNotions.S.Loc

theorem GlobalTheory.ResidueCharacterDense.psi_eq {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hE : Module.finrank F E = 2) {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
    (A : LocAt F E sig p) [Fact (resChar p).Prime] (x : E) :
    ∃ a : ℚ, (∃ n : ℕ, a.den = (resChar p) ^ n) ∧
      ‖Algebra.trace ℚ_[resChar p] A.Fp (A.ιF (Algebra.trace F E x)) - (a : ℚ_[resChar p])‖ ≤ 1 ∧
      A.psiE (A.ιE x) = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) := by sorry
