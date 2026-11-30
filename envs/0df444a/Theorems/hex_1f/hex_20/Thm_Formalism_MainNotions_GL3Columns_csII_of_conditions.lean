-- Prove2me | Theorems.hex_1f.hex_20.Thm_Formalism_MainNotions_GL3Columns_csII_of_conditions
-- name    : Formalism.MainNotions.GL3Columns.csII_of_conditions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:35.873858+00:00
-- url     : https://prove2.me/theorems/1f202b0a-1537-5420-a197-cd30da7c749f
-- title:
--   GL3 Columns: cs II of conditions
-- statement:
--   The GL3 Columns construction uses the cs II of conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L1299-L1301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L1299-L1301

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3

theorem Formalism.MainNotions.GL3Columns.csII_of_conditions {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {Q : DtAd D} (hp : aux₃ D cc δ e Q)
    (h1 : admG1 D) (h2 : IntertwinerUnitary D) (h3 : admissible_poisson D) : csII D cc δ := by sorry
