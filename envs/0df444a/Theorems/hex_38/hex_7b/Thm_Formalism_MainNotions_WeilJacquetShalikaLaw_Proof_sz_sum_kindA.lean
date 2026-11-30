-- Prove2me | Theorems.hex_38.hex_7b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_sum_kindA
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_sum_kindA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:48.097377+00:00
-- url     : https://prove2.me/theorems/387b03b1-3d75-5fb5-aa5a-d964b6e5ec6d
-- title:
--   Proof: sz sum kind A
-- statement:
--   The Proof construction uses the sz sum kind A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L104-L109

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.sz_sum_kindA {D : D7} {p : ℕ} (hns : ¬ IsSg D p) (f : Bool × HH D → ℝ) :
    ∑ z ∈ kindA D p, f z = ∑ t : HH D, f (false, t) := by sorry
