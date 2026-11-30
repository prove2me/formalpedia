-- Prove2me | Theorems.hex_1c.hex_f5.Thm_Formalism_MainNotions_GL3Columns_AdLift_unit_abs_of_normalisation
-- name    : Formalism.MainNotions.GL3Columns.AdLift.unit_abs_of_normalisation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:33.561054+00:00
-- url     : https://prove2.me/theorems/1cf5f098-cb87-5eb9-a625-d1a18cc3c819
-- title:
--   Ad Lift: unit abs of normalisation
-- statement:
--   The Ad Lift construction uses the unit abs of normalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L407-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L407-L412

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

theorem Formalism.MainNotions.GL3Columns.AdLift.unit_abs_of_normalisation {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {Q : DtAd D} {u : D.what₂.Word}
    {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {O : LiftObj D C} {i : ℕ} (A : AdLift D cc δ e Q O i) (h : kjOne D cc δ)
    (he : e00 D e (D.R.N i) (D.R.N (i + 1)) ∈ TT D (tor0 D cc δ) (D.R.N i) (D.R.N (i + 1))) (hw : A.WeightGeneratorsInLattice) :
    ∃ c0 : ℂ, A.Θ.IsResidueClassZero c0 ∧ ‖c0‖ = (Real.sqrt (normSq D (tor0 D cc δ) (La0 D (tor0 D cc δ) (D.R.N i) (D.R.N (i + 1)))
      (e00 D e (D.R.N i) (D.R.N (i + 1)))))⁻¹ := by sorry
