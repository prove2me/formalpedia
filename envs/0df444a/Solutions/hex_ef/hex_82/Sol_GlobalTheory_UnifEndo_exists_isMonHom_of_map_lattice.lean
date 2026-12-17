-- Prove2me | solution 1 for GlobalTheory.UnifEndo.exists_isMonHom_of_map_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:46:22.123249+00:00
-- url     : https://prove2.me/submissions/16d8eb6b-9275-40d4-9801-d3bcba4caf72

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_8f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfHolUnif
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndomorphismOfLatticePreservingLinear
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_33.hex_b2.Thm_GlobalTheory_HolUnifEnd_exists_isMonHom_of_map_lattice
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_7e.hex_5a.Thm_GlobalTheory_RealMult_Obj_exists_isMonHom_of_map_lattice
import Theorems.hex_ce.hex_a6.Thm_GlobalTheory_TorusAction_smoothOfRelativeDimension_of_holUnif
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_exists_isMonHom_of_map_lattice
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.UnifEndo
namespace GlobalTheory.UnifEndo
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (g : ℕ) (u : HolUnif A L g)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ l ∈ u.Λ, F l ∈ u.Λ) → ∃ f : A ⟶ A, IsMonHom f ∧ ∀ z, u.ex (F z) = u.ex z ≫ f := by
  intro A _ hA L g u F hF
  exact GlobalTheory.HolUnifEnd.exists_isMonHom_of_map_lattice A g hA
    (GlobalTheory.TorusAction.smoothOfRelativeDimension_of_holUnif A hA u) L u F hF
end GlobalTheory.UnifEndo
