-- Prove2me | Theorems.hex_13.hex_f1.Thm_UpperTheory_V_Two_idxTwo
-- name    : UpperTheory.V.Two.idxTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:51:32.177371+00:00
-- url     : https://prove2.me/theorems/13f1292a-ca51-4d21-ab10-73a8c47f18ba
-- title:
--   Two: idx Two
-- statement:
--   The Two construction uses the idx Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IdxTwo.lean#L80-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IdxTwo.lean#L80-L102

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_4f.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_SqZero
import Definitions.hex_68.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_InvTwo
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxTwo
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

theorem UpperTheory.V.Two.idxTwo :
    ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (U V : Subgroup Γ) (S : Set Γ) (n : ℕ), U ≤ V → IsOpen (U.subgroupOf V : Set V) → U.relIndex V ∣ 2 → (∀ v ∈ V, ∀ s ∈ S, v⁻¹ * s * v ∈ S) → (∀ s ∈ S, s ∈ V → s ∈ U) →
      CardLe (CharOff V S 2) n → CardLe (CharOff U S 2) (n ^ 2) := by sorry
