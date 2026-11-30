-- Prove2me | Theorems.hex_12.hex_ca.Thm_Formalism_L2_Fam_ThC_actC_cusp
-- name    : Formalism.L2.Fam.ThC.actC_cusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:41:56.734494+00:00
-- url     : https://prove2.me/theorems/12ca1779-3ceb-57ee-8293-01189bb462a7
-- title:
--   Th C: act C cusp
-- statement:
--   The Th C construction uses the act C cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCF.lean#L223-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCF.lean#L223-L242

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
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

theorem Formalism.L2.Fam.ThC.actC_cusp (h : SmRight D) (V : HSp D) (k : GA D V) (hk : k ∈ GfC V ∨ k ∈ GinfC V) :
    ∀ F ∈ cuspC D V, actC h V k hk F ∈ cuspC D V := by sorry
