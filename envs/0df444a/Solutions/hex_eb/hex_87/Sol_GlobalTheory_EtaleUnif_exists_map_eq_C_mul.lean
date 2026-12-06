-- Prove2me | solution 1 for GlobalTheory.EtaleUnif.exists_map_eq_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:37.341586+00:00
-- url     : https://prove2.me/submissions/f97bfaf6-3b18-4668-a284-ba7a2d88cf23

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealGeneratedByPoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleUnif
open Polynomial
namespace GlobalTheory.EtaleUnif
theorem _root_.solution {k K : Type} [CommRing k] [IsDomain k] [Field K] [Algebra k K]
    [IsFractionRing k K] (f : K[X]) :
    ∃ c : k, c ≠ 0 ∧ ∃ P : k[X], P.map (algebraMap k K) = C (algebraMap k K c) * f := by
  obtain ⟨c, hc, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k) f
  refine ⟨c, nonZeroDivisors.ne_zero hc, _, hP.trans ?_⟩
  rw [← smul_eq_C_mul, algebraMap_smul]
end GlobalTheory.EtaleUnif
