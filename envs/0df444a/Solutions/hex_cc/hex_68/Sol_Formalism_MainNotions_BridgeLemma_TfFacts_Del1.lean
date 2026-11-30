-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.Del1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:27.015369+00:00
-- url     : https://prove2.me/submissions/e163b839-61c8-4ddc-bd28-b767874ecc6f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_62.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_five_le_k_real
import Theorems.hex_6f.hex_16.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_log
import Theorems.hex_4a.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_two_le_degree_bis
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
namespace TfFacts
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) : (1 : ℝ) ≤ D.s.Del := by
  refine le_trans ?_ F.hDel
  refine Real.one_le_rpow ?_ F.hCl0.le
  have h1 := five_le_k_real D
  have h2 := two_le_degree_bis D
  have h3 := one_le_scale_log large₂
  nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
end TfFacts
end Formalism.MainNotions.BridgeLemma
