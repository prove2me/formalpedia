-- Prove2me | solution 1 for GlobalTheory.T.exists_e8ThetaPower_over_moduli_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:38:30.11386+00:00
-- url     : https://prove2.me/submissions/f427a186-164e-47e2-857c-be39bfff2d7f

import Mathlib
import Definitions.hex_73.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8ThetaPowerOverModuliDomain
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_a6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8ThetaPowerOverModuliDomainStatement
import Theorems.hex_1a.hex_88.Thm_GlobalTheory_Poinc_exists_sharpOver_domain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ), IsE8 W → ∀ (R : Type) [CommRing R] [IsDomain R] (u : Sp R ⟶ F.X), ∃ P : PolAV (Sp R), SharpOver F W P u := by
  first | exact @GlobalTheory.Poinc.exists_sharpOver_domain | exact GlobalTheory.Poinc.exists_sharpOver_domain | (intros; apply GlobalTheory.Poinc.exists_sharpOver_domain <;> assumption)
end _root_.GlobalTheory.T
