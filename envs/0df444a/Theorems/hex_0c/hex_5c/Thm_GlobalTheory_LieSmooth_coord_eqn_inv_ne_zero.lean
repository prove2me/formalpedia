-- Prove2me | Theorems.hex_0c.hex_5c.Thm_GlobalTheory_LieSmooth_coord_eqn_inv_ne_zero
-- name    : GlobalTheory.LieSmooth.coord_eqn_inv_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:52.069189+00:00
-- url     : https://prove2.me/theorems/0c5c4cee-8b9d-5913-8190-72858db4dc93
-- title:
--   Lie Smooth: coord eqn inv ne zero
-- statement:
--   The Lie Smooth construction uses the coord eqn inv ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationEigenframePoint.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationEigenframePoint.lean#L18-L37

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentTriEquation
import Definitions.hex_e8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationEigenframePoint
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.coord_eqn_inv_ne_zero : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e) {k : Type} [Field k] [NumberField k] {φ : c.F →+* k} {x : Sp k ⟶ Z.X} (p : Sp k ⟶ Y.Y.X) (g : EigFrame Z φ x) (n : Letter Dw → ℤ), Y.Carries p g → ∃ a : k, a ≠ 0 ∧ IsCoord Y p g n (((eqn (divOf Y n) (below p))⁻¹ : Y.Y.Fnˣ) : Y.Y.Fn) a := by sorry
