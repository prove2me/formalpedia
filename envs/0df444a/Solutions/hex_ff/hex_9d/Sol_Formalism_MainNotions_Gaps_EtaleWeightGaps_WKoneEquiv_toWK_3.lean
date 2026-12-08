-- Prove2me | solution 3 for Formalism.MainNotions.Gaps.EtaleWeightGaps.WKoneEquiv_toWK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:29:24.075554+00:00
-- url     : https://prove2.me/submissions/1cf6670a-f0c2-4723-9c58-2dc6ccd37225

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
theorem solution (u : WeightFamilies.Wt D j) (x : ↥(HK X la w u)) :
    WKoneEquiv X la w u (toWK X la w u 1 x) = toA0K X la w u x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold WKoneEquiv; try unfold toWK; try unfold toA0K; first | rfl | ring | abel | norm_num | simp_all | grind)
