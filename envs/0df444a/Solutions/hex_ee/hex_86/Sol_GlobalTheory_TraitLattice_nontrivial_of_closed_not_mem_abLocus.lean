-- Prove2me | solution 1 for GlobalTheory.TraitLattice.nontrivial_of_closed_not_mem_abLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:12.987345+00:00
-- url     : https://prove2.me/submissions/d22c798e-6ec2-471e-8263-838ffb3c8370

import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfUnifOfSubsingleton
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
import Definitions.hex_eb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelian
import Theorems.hex_a9.hex_9f.Thm_GlobalTheory_Ex_GoodTrait_range_subset_abLocus
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_26.hex_e4.Thm_GlobalTheory_ModelSum_range_subset_abLocus
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_12.hex_66.Thm_GlobalTheory_isAbelianScheme_of_unif_of_subsingleton
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.TraitLattice
namespace GlobalTheory.TraitLattice
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (T : CDVR) (y : Sp T.V ⟶ Y.X) (t : SAB H (Sp T.V)) (_ : SABMap t Y.t y) (P : PELUnif (maximalIdeal T.V) t), y (closedPoint T.V) ∉ abLocus Y.t.G → Nontrivial P.D.toPre.X := by
  intro E _ _ _ H D l Xo c O _ β Y T y t m P hy
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have hab := GlobalTheory.isAbelianScheme_of_unif_of_subsingleton GlobalTheory.allSixLaws.1 GlobalTheory.allSixLaws.2.1 T.V T.cpl
    P.D P.A t.G t.semi P.U hn
  exact hy (GlobalTheory.ModelSum.range_subset_abLocus m hab.proper ⟨closedPoint T.V, rfl⟩)
end GlobalTheory.TraitLattice
