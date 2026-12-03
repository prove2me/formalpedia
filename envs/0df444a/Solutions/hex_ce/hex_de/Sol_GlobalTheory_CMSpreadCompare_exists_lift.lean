-- Prove2me | solution 1 for GlobalTheory.CMSpreadCompare.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:52.634897+00:00
-- url     : https://prove2.me/submissions/e9b73f09-0224-473e-bcc4-1d090598eb8b

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CMUniformizationSpread
import Definitions.hex_7d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyBaseChange
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {k R : Type} [CommRing k] [CommRing R] {X : Scheme.{0}} {a : k →+* R} {y : Sp R ⟶ X}
  {T : SAB H X} {t : SAB H (Sp R)} (m : SABMap t T y)
namespace GlobalTheory.CMSpreadCompare
theorem _root_.solution {A : Over (Sp k)} (φ : curveOver A a y ⟶ T.G) :
    ∃ φ' : (Over.pullback (spMap a)).obj A ⟶ t.G, φ'.left ≫ m.φ = φ.left :=
  ⟨Over.homMk (m.cart.1.lift φ.left (pullback.snd _ _) (Over.w φ)) (m.cart.1.lift_snd _ _ _), m.cart.1.lift_fst _ _ _⟩
end GlobalTheory.CMSpreadCompare
