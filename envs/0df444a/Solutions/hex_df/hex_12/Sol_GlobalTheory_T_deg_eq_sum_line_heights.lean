-- Prove2me | solution 1 for GlobalTheory.T.deg_eq_sum_line_heights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:17.477337+00:00
-- url     : https://prove2.me/submissions/769c69fc-63aa-4f02-93fb-75fc6bbc70f3

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegEqSumLineHeights
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_d9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegEqSumLineHeightsStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_09.hex_56.Thm_GlobalTheory_LatFlag_deg_eq_sum_lineHt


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : HermFam K V) (E : Submodule (𝓞 K) V) (r : ℕ) (v : Fin r → V), E.FG → LinearIndependent K v → Submodule.span K (E : Set V) = Submodule.span K (Set.range v) → deg h E = ∑ i, lineHt h E v i := by
  first | exact @GlobalTheory.LatFlag.deg_eq_sum_lineHt | exact GlobalTheory.LatFlag.deg_eq_sum_lineHt | (intros; apply GlobalTheory.LatFlag.deg_eq_sum_lineHt <;> assumption)
end _root_.GlobalTheory.T
