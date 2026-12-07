-- Prove2me | solution 1 for GlobalTheory.StdUnn.PolesModel.isSection_stdSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:49.571889+00:00
-- url     : https://prove2.me/submissions/4eb6a125-4343-4ded-bf20-044d23225b2c

import Mathlib
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIff
import Definitions.hex_b8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryHeightIsSiegelHeightFunction
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Theorems.hex_bc.hex_ab.Thm_GlobalTheory_StdUnn_PolesModel_continuous_modP
import Theorems.hex_b1.hex_69.Thm_GlobalTheory_StdUnn_PolesModel_isIwasawa
import Theorems.hex_70.hex_1b.Thm_GlobalTheory_StdUnn_PolesModel_height_eq
import Theorems.hex_07.hex_bc.Thm_GlobalTheory_StdUnn_PolesModel_isSection_iff
import Theorems.hex_bb.hex_26.Thm_GlobalTheory_AdelicU_height_eq
import Theorems.hex_40.hex_cb.Thm_GlobalTheory_Doubling_IsIwasawa_flatSec_mem
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_StdUnn_HeightExists_isClosed_P
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_StdUnn_HeightExists_isCompact_K
import Theorems.hex_cf.hex_56.Thm_GlobalTheory_StdUnn_Model_isClosed_P
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_StdUnn_Model_isCompact_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.PolesModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.HeightExists GlobalTheory.Eis
variable {D : D7} {n : ℕ}
namespace GlobalTheory.StdUnn.PolesModel
theorem _root_.solution {χ : (AE D)ˣ →* Circle} {H : G D n → ℝ≥0} (h : IsHeight H) {s₁ : ℂ} {φ : G D n → ℂ}
    (hφ : IsSection χ s₁ φ) (s : ℂ) : IsSection χ s (stdSec H φ s₁ s) := by
  haveI := t2Space_adeleRing' (F := D.host.F)
  rw [height_eq h, isSection_iff]
  exact isIwasawa.flatSec_mem isClosed_P continuous_modP isCompact_K (isSection_iff.1 hφ) s
end GlobalTheory.StdUnn.PolesModel
