-- Prove2me | Theorems.hex_1e.hex_e3.Thm_UpperTheory_V_Ws_redDim
-- name    : UpperTheory.V.Ws.redDim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:32.780876+00:00
-- url     : https://prove2.me/theorems/1ee331d2-46a6-5d15-b1de-c5d139bf4f95
-- title:
--   Ws: red Dim
-- statement:
--   The Ws construction uses the red Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedDim.lean#L88-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RedDim.lean#L88-L123

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_75.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerHom
import Definitions.hex_80.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.redDim :
    ∀ {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] (R : Type) [CommRing R] [Algebra Λ R] [IsCO Λ R] (n : ℕ),
          Module.rank (ResidueField Λ) (PtDer (res Λ R) (ResidueField Λ)) ≤ n → ringKrullDim R ≤ (n + 1 : ℕ) := by sorry
