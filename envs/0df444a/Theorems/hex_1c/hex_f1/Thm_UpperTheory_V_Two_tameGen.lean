-- Prove2me | Theorems.hex_1c.hex_f1.Thm_UpperTheory_V_Two_tameGen
-- name    : UpperTheory.V.Two.tameGen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:32:45.406541+00:00
-- url     : https://prove2.me/theorems/1cf125f4-b464-5b28-aee9-1f8627cae1d7
-- title:
--   Two: tame Gen
-- statement:
--   The Two construction uses the tame Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/TameGen.lean#L7-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/TameGen.lean#L7-L60

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_22.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_TameGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise

theorem UpperTheory.V.Two.tameGen :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω), ¬ A.valuation (l : Ω) < 1 →
      ∃ γ : Ine (F := F) A, ∀ φ : Ine (F := F) A → ZMod l, IsLocallyConstant φ → (∀ a b, φ (a * b) = φ a + φ b) → φ γ = 0 → ∀ σ, φ σ = 0 := by sorry
