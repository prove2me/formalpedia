-- Prove2me | Theorems.hex_21.hex_5f.Thm_GlobalTheory_HCFGL_finiteDimensional_single
-- name    : GlobalTheory.HCFGL.finiteDimensional_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:27:35.267438+00:00
-- url     : https://prove2.me/theorems/215f6b3e-9860-589c-b54a-72e2ecc4f3c4
-- title:
--   HCFGL: finite Dimensional single
-- statement:
--   The HCFGL construction uses the finite Dimensional single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFinitenessTotallyComplexGLProof.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFinitenessTotallyComplexGLProof.lean#L13-L33

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMemStatement
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunctionStatement
import Definitions.hex_ba.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypesStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsSpanLevelStatement
import Definitions.hex_e8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
open GlobalTheory GlobalTheory.HCFGL

theorem GlobalTheory.HCFGL.finiteDimensional_single (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (ih : ∀ b < a, ∀ L : Subgroup (GL (Fin b) (Af E)), IsOpen (L : Set (GL (Fin b) (Af E))) →
      ∀ W : Submodule ℂ (Kinf E b → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E b) → ℂ), X.Finite →
      ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ (formsGL E b L W X N)))
    (L : Subgroup (GL (Fin a) (Af E))) (hL : IsOpen (L : Set (GL (Fin a) (Af E))))
    (W : Submodule ℂ (Kinf E a → ℂ)) (hW : FiniteDimensional ℂ W) (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) :
    FiniteDimensional ℂ (Submodule.span ℂ (formsGL E a L W {χ} N)) := by sorry
