-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.approx_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:22.762351+00:00
-- url     : https://prove2.me/submissions/2dd74798-5910-4f98-8657-66aff2cbf5ee

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_72.hex_9d.Thm_Formalism_L2_SG_Pf_AlTieLG_approx
import Theorems.hex_9a.hex_91.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_approx
import Theorems.hex_cc.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_approx
import Theorems.hex_24.hex_92.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_approx
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_55.hex_0a.Thm_PI_TCS_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution (β : v.adicCompletion F) (hβ : ‖β‖ ≤ 1) : ∃ b : 𝓞 F, ‖β - iotaR v b‖ < 1 := by
  have hβ' : Valued.v β ≤ 1 := Valued.toNormedField.norm_le_one_iff.1 hβ
  obtain ⟨r, hr⟩ := approx (K := F) v ⟨β, hβ'⟩ 1
  refine ⟨r, Valued.toNormedField.norm_lt_one_iff.2 (lt_of_le_of_lt hr ?_)⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num
end Formalism.L2.SG.Pf.AlTieLG
