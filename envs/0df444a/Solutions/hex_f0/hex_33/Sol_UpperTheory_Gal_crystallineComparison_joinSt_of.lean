-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.joinSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:40.433876+00:00
-- url     : https://prove2.me/submissions/76b36134-4de6-4a2f-8568-dd13c5fba990

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_2b.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleOfCrystalline
import Theorems.hex_a3.hex_c4.Thm_UpperTheory_Gal_crystallineComparison_admissible_of_crystalline
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct Module Matrix
open scoped Formalism.Per
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
namespace UpperTheory.Gal.crystallineComparison
theorem _root_.solution (h1 : JoinAbs) (h2 : BoundSt) (h3 : StOfCr) (h4 : AnnTied) : JoinSt := by
  intro l _ P AI hT K LL c hc V _ _ a b ρ f q n T hcr hann U _ _ ρU i TU θ a1 a2 a3 a4 a5 a6 W _ _ _ _ ρW I _ C _ _ ρC e b1 b2 b3
  haveI : Module.Finite ℚ_[l] V := Module.Finite.of_basis b
  obtain ⟨hB, hcm⟩ := h2 l P AI hT K LL
  obtain ⟨hA, hD⟩ := h3 l P AI hT K V ρ (admissible_of_crystalline l P K V ρ hcr)
  exact h1 ℚ_[l] _ _ (σSt P K) (ψSt P f) (hcm f) ↥LL.1 _ hB V ρ q n T hA (hD f q n T (h4 l P AI hT K c hc V a b ρ f q n T hann))
    U ρU i TU θ a1 a2 a3 a4 a5 a6 W ρW I C ρC e b1 b2 b3
end UpperTheory.Gal.crystallineComparison
