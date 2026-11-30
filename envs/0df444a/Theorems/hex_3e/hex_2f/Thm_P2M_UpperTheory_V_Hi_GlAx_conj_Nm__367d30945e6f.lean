-- Prove2me | Theorems.hex_3e.hex_2f.Thm_P2M_UpperTheory_V_Hi_GlAx_conj_Nm__367d30945e6f
-- name    : P2M_UpperTheory_V_Hi_GlAx_conj_Nm__367d30945e6f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:01.735127+00:00
-- url     : https://prove2.me/theorems/3e2febed-4f78-587b-ab22-4c77e70a3176
-- title:
--   P2 M Upper Theory V Hi Gl Ax conj Nm  367d30945e6f: P2 M Upper Theory V Hi Gl Ax conj Nm  367d30945e6f
-- statement:
--   The P2 M Upper Theory V Hi Gl Ax conj Nm  367d30945e6f construction uses the P2 M Upper Theory V Hi Gl Ax conj Nm  367d30945e6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L300-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L300-L305

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_UpperTheory_V_Hi_GlAx_conj_Nm__367d30945e6f (a : Fin n → ℤ) {c c' : ℕ} (ha : ∀ i j, j < i → c' + a i ≤ c + a j) {y : GL (Fin n) k}
    (hy : y ∈ (glData k n).Nm c) : (upow k n a)⁻¹ * y * upow k n a ∈ (glData k n).Nm c' := by sorry

alias «UpperTheory».«V».«Hi».«GlAx».«conj_Nm'» := P2M_UpperTheory_V_Hi_GlAx_conj_Nm__367d30945e6f
