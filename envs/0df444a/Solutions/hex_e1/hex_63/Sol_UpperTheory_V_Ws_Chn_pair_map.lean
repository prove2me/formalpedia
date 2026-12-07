-- Prove2me | solution 1 for UpperTheory.V.Ws.Chn.pair_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:53.21802+00:00
-- url     : https://prove2.me/submissions/53f3b269-e5f2-40a4-8011-441f749097b3

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_39.hex_ef.Thm_GlobalTheory_AutFunCompare_adj_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_41.hex_c6.Thm_UpperTheory_V_Ws_Cg_trans
import Theorems.hex_17.hex_35.Thm_UpperTheory_V_Ws_adj_map
import Theorems.hex_ce.hex_1d.Thm_UpperTheory_V_Ws_gsp_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R}
namespace UpperTheory.V.Ws.Chn
theorem _root_.solution {P : PD Φ.ι Γ R} (h : Φ.IsPair a P) (f : R →+* R') : Φ.IsPair (f.comp a) (P.map f) := by
  have cj : ∀ n X : M4 R, adj (n.map f) * X.map f * n.map f = (adj n * X * n).map f := fun n X => by
    rw [Matrix.map_mul, Matrix.map_mul, adj_map]
  refine ⟨fun g => gsp_map f (h.mult g), fun g hg => ?_, fun i j hij => ?_, fun v => ⟨?_, fun i => ?_, fun i j hij => ?_⟩,
    fun v s hs i j hij => ?_, fun v s hs i => ?_⟩
  · show (P.r g).map f = 1
    rw [h.kill g hg, Matrix.map_one _ (map_zero f) (map_one f)]
  · show f (P.r Φ.g0 i j) = 0
    rw [h.nrm hij, map_zero]
  · exact map_one f ▸ gsp_map f (h.low v).1
  · show f (P.n v i i) = 1
    rw [(h.low v).2.1, map_one]
  · show f (P.n v i j) = 0
    rw [(h.low v).2.2 i j hij, map_zero]
  · show (adj ((P.n v).map f) * (P.r s).map f * (P.n v).map f : M4 R') i j = 0
    rw [cj, Matrix.map_apply, h.flag v s hs i j hij, map_zero]
  · show (adj ((P.n v).map f) * (P.r s).map f * (P.n v).map f : M4 R') i i = 1
    rw [cj, Matrix.map_apply]
    exact (congrArg f (h.mu v s hs i)).trans (map_one f)
end UpperTheory.V.Ws.Chn
