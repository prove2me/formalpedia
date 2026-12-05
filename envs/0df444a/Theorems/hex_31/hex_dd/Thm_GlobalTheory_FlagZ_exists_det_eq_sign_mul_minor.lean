-- Prove2me | Theorems.hex_31.hex_dd.Thm_GlobalTheory_FlagZ_exists_det_eq_sign_mul_minor
-- name    : GlobalTheory.FlagZ.exists_det_eq_sign_mul_minor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:06:16.001579+00:00
-- url     : https://prove2.me/theorems/31dde0ed-f754-59a0-95a8-53fc5631a7ab
-- title:
--   Flag Z: exists det eq sign mul minor
-- statement:
--   The Flag Z construction uses the exists det eq sign mul minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean#L36-L48

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]

theorem GlobalTheory.FlagZ.exists_det_eq_sign_mul_minor (g : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1)) (e : Fin l → Fin N)
    (he : Function.Injective e) :
    ∃ (I : Rows N l) (ε : ℤˣ), (g.submatrix e (Fin.castLE l.is_le)).det = ((ε : ℤ) : A) * minor g l I := by sorry
