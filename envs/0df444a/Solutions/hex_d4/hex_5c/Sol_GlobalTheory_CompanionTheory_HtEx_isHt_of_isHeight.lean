-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtEx.isHt_of_isHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:34.540173+00:00
-- url     : https://prove2.me/submissions/06d8a96f-4e06-434b-9683-bdd81c3d2aef

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_79.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightFunctionsExist
import Theorems.hex_ee.hex_44.Thm_GlobalTheory_CompanionTheory_HtEx_continuous_of_decomp
import Theorems.hex_db.hex_6c.Thm_GlobalTheory_CompanionTheory_HtEx_continuous_delta
import Theorems.hex_ad.hex_34.Thm_GlobalTheory_CompanionTheory_HtEx_absA_pos
import Theorems.hex_35.hex_b7.Thm_GlobalTheory_CompanionTheory_HtEx_delta_eq
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_CompanionTheory_HtEx_height_eq
import Theorems.hex_bb.hex_26.Thm_GlobalTheory_AdelicU_height_eq
import Theorems.hex_20.hex_17.Thm_GlobalTheory_BorelModulus_delta_eq
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_StdUnn_HeightExists_isClosed_P
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_StdUnn_HeightExists_isCompact_K
import Theorems.hex_bc.hex_7c.Thm_GlobalTheory_StdUnn_Iwasawa_exists_mul
import Theorems.hex_64.hex_b1.Thm_GlobalTheory_StdUnn_LeftInvSect_exists_blkA
import Theorems.hex_cf.hex_56.Thm_GlobalTheory_StdUnn_Model_isClosed_P
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_StdUnn_Model_isCompact_K
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtEx
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.HtEx
theorem _root_.solution {H : G D n → ℝ≥0} (hH : IsHeight H) : PositivityTheory.Rg.Rsw.IsHt H := by
  refine ⟨continuous_of_decomp HeightExists.isClosed_P HeightExists.isCompact_K H delta continuous_delta
    (Iwasawa.exists_mul D n) (fun p k hk => height_eq hH p hk), ?_, ?_⟩
  · intro g
    obtain ⟨p, hp, k, hk, rfl⟩ := Iwasawa.exists_mul D n g
    rw [height_eq hH ⟨p, hp⟩ hk]
    obtain ⟨a, ha⟩ := LeftInvSect.exists_blkA hp
    rw [delta_eq hp ha]
    exact absA_pos _
  · intro q hq a ha g
    obtain ⟨p, hp, k, hk, rfl⟩ := Iwasawa.exists_mul D n g
    rw [← mul_assoc, height_eq hH ⟨q * p, (P D n).mul_mem hq hp⟩ hk, height_eq hH ⟨p, hp⟩ hk,
      ← delta_eq hq ha]
    exact map_mul delta (⟨q, hq⟩ : P D n) ⟨p, hp⟩
end GlobalTheory.CompanionTheory.HtEx
