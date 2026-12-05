-- Prove2me | Theorems.hex_33.hex_e8.Thm_GlobalTheory_FlagZ_det_lowMat_lead
-- name    : GlobalTheory.FlagZ.det_lowMat_lead
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:06.923687+00:00
-- url     : https://prove2.me/theorems/33e84927-04e0-5e23-9707-338b920e91b3
-- title:
--   Flag Z: det low Mat lead
-- statement:
--   The Flag Z construction uses the det low Mat lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean#L59-L68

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
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))

theorem GlobalTheory.FlagZ.det_lowMat_lead (τ : ι) (m : Fin (N + 1)) :
    ((lowMat a l τ).submatrix (Fin.castLE m.is_le) (Fin.castLE m.is_le)).det = 1 := by sorry
