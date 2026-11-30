-- Prove2me | Theorems.hex_41.hex_79.Thm_Formalism_L2_Fam_ThC_petC_pos
-- name    : Formalism.L2.Fam.ThC.petC_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:13:25.819157+00:00
-- url     : https://prove2.me/theorems/4179d95f-1715-5d9f-9ebc-8e64933560e1
-- title:
--   Th C: pet C pos
-- statement:
--   The Th C construction uses the pet C pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCF.lean#L462-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCF.lean#L462-L501

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_9f.hex_03.Thm_Formalism_L2_Theta_ThetaTied_petC_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Fam.ThC.petC_pos (hE : VolEx D) (hA : SmAdd D) (hC : CuspInt D) (hI : PetInt D) (petF : HSp D → ℝ) (hp : ∀ V, 0 < petF V)
    (V : HSp D) (F : cuspC D V) (hF : F ≠ 0) : 0 < (petC petF V F.1 F).re := by sorry
