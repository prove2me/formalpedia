-- Prove2me | Theorems.hex_43.hex_b7.Thm_GroundTheory_Arith_Abelian_Isogeny_conj_eq_self
-- name    : GroundTheory.Arith.Abelian.Isogeny.conj_eq_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:42:07.030452+00:00
-- url     : https://prove2.me/theorems/43b72575-6921-529a-bc12-d0a3383ce07a
-- title:
--   Isogeny: conj eq self
-- statement:
--   The Isogeny construction uses the conj eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean#L159-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeGalois.lean#L159-L215

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [DecidableEq Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Arith.Abelian.Isogeny.conj_eq_self [IsAlgClosed Ω] (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ z : Ω, IsAlgebraic F z → g z = z)
    (ψ : Isogeny (E.baseChange Ω) (E'.baseChange Ω)) : ψ.conj g = ψ := by sorry
