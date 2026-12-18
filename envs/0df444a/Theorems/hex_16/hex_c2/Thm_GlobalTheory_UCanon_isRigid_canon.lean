-- Prove2me | Theorems.hex_16.hex_c2.Thm_GlobalTheory_UCanon_isRigid_canon
-- name    : GlobalTheory.UCanon.isRigid_canon
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:26:54.518826+00:00
-- url     : https://prove2.me/theorems/16c24186-108a-526a-89ed-87326142fe29
-- title:
--   UCanon: is Rigid canon
-- statement:
--   The UCanon construction uses the is Rigid canon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalDataRigidAlongStratum.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalDataRigidAlongStratum.lean#L24-L45

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_77.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffPow
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRigidityTangentVectorConstantStatement
import Definitions.hex_68.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRigiditySndEqZeroCanonicalChartStatement
import Definitions.hex_48.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalDataRigidAlongStratum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.UCanon.isRigid_canon : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (C : MonoFam Xo c φ R) (Cn : Canon C), GlobalTheory.RigChart.IsRigid C.P.D.toPre C.s (fun i => (l.M' : ℤ) • C.δ i) := by sorry
