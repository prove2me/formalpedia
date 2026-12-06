-- Prove2me | solution 1 for GlobalTheory.ThKTorusLatSum.norm_pi_mixedEmbedding_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:23:43.258217+00:00
-- url     : https://prove2.me/submissions/12a78e50-5325-4401-8abf-ab869b5ecc0d

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound
import Theorems.hex_e2.hex_93.Thm_GlobalTheory_ThKTorusLatSum_norm_mixedEmbedding_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorusLatSum
open mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThKTorusLatSum
theorem _root_.solution {κ : Type} [Fintype κ] (ξ : κ → F) :
    ‖((fun j => mixedEmbedding F (ξ j)) : κ → NumberField.mixedEmbedding.mixedSpace F)‖ ≤ ∑ j, ∑ w : InfinitePlace F, w (ξ j) := by
  have hs : 0 ≤ ∑ j, ∑ w : InfinitePlace F, w (ξ j) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => apply_nonneg w _
  refine (pi_norm_le_iff_of_nonneg hs).mpr fun j => (norm_mixedEmbedding_le (ξ j)).trans ?_
  exact Finset.single_le_sum (f := fun j => ∑ w : InfinitePlace F, w (ξ j))
    (fun j _ => Finset.sum_nonneg fun w _ => apply_nonneg w _) (Finset.mem_univ j)
end GlobalTheory.ThKTorusLatSum
