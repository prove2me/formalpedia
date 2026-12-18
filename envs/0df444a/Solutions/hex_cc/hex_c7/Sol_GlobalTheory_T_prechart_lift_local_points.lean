-- Prove2me | solution 1 for GlobalTheory.T.prechart_lift_local_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:15.468012+00:00
-- url     : https://prove2.me/submissions/31fb4c05-b05f-474e-ad4b-610c7b2ed500

import Mathlib
import Definitions.hex_26.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartLiftLocalPoints
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_a1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartLiftLocalPointsStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_66.hex_79.Thm_GlobalTheory_GroupBplus_Aff_exists_chart_of_residue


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (q : PrimeSpectrum R) (c : PreChart G N q) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B] (x : Tors G N B), Set.range (torsMap (IsScalarTower.toAlgHom R B (IsLocalRing.ResidueField B)) x).1.left ⊆ c.W → ∃ ψ : c.C →ₐ[R] B, torsMap ψ c.j = x := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_chart_of_residue | exact GlobalTheory.GroupBplus.Aff.exists_chart_of_residue | (intros; apply GlobalTheory.GroupBplus.Aff.exists_chart_of_residue <;> assumption)
end _root_.GlobalTheory.T
