-- Prove2me | Theorems.hex_0a.hex_51.Thm_UpperTheory_V_Hi_GlAx_uniq
-- name    : UpperTheory.V.Hi.GlAx.uniq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:32.304251+00:00
-- url     : https://prove2.me/theorems/0a5185be-00f7-419d-b82c-c6229f237ea0
-- title:
--   Gl Ax: uniq
-- statement:
--   The Gl Ax construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L92-L105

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

theorem UpperTheory.V.Hi.GlAx.uniq {R : Type} [CommRing R] {n : ℕ} {x y : GL (Fin n) R} (t : Fin n → Rˣ) (hx : x ∈ unipB R (Fin n))
    (hy : y ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R)) (h : x * diagT R (Fin n) t * y = 1) :
    x = 1 ∧ diagT R (Fin n) t = 1 := by sorry
