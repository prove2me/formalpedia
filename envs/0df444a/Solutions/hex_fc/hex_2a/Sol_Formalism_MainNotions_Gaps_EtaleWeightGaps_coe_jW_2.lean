-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.EtaleWeightGaps.coe_jW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:18.749346+00:00
-- url     : https://prove2.me/submissions/a7fdfdb2-7f17-4491-ba65-b24c4e642fab

import Definitions.hex_76.hex_0d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FirstLengthLePrimeBound
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Definitions.hex_14.hex_94.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevelsQDesc
import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)
theorem solution (x : ↥(T0.WL X ka la)) : (jW X la N ka x : Rp X la N) = bcV X la N (x : X.Vl la) := by 
  rfl
