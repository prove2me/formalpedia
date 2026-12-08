-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.EtaleWeightGaps.tiedZ_reQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:28:58.887359+00:00
-- url     : https://prove2.me/submissions/0b106b26-2afd-4404-a749-572dd2245f68

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (rq : ℕ) (th : Fin rq → B.Mlat j ka)
theorem solution (S : Scal B) (T : ℕ) (Gc : ℝ) :
    ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF).TiedZ S T Gc ↔ G0.TiedZ S T Gc := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold GlobalFamilyData; try unfold TiedZ; try unfold G0.TiedZ; first | tauto | simp_all | grind | aesop)
