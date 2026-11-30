-- Prove2me | Theorems.hex_20.hex_9e.Thm_UpperTheory_V_Hi_GlAx_conj_Kc
-- name    : UpperTheory.V.Hi.GlAx.conj_Kc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:29:55.05297+00:00
-- url     : https://prove2.me/theorems/209e4e48-d6a3-4c1c-8520-0cab2e2fe056
-- title:
--   Gl Ax: conj Kc
-- statement:
--   The Gl Ax construction uses the conj Kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L244-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L244-L251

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

theorem UpperTheory.V.Hi.GlAx.conj_Kc {c c' : ℤ} {S : Subgroup (GL (Fin n) k)} {g : GL (Fin n) k} (hS : g ∈ S) (h : Bd c g ∧ Bd c g⁻¹)
    (t : Fin n → kˣ) (a : Fin n → ℤ) (ht : ∀ i, valuation k (t i : k) = uniformizer k ^ a i)
    (H : ∀ i j, (∀ x ∈ S, (x.val - 1) i j = 0) ∨ c' + a j ≤ c + a i) :
    Bd c' (diagT k (Fin n) t * g * (diagT k (Fin n) t)⁻¹) ∧
      Bd c' (diagT k (Fin n) t * g * (diagT k (Fin n) t)⁻¹)⁻¹ := by sorry
