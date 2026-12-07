-- Prove2me | Theorems.hex_05.hex_16.Thm_GroundTheory_Global_Elliptic_adjoin_j_curve_eq_hilbertClassField
-- name    : GroundTheory.Global.Elliptic.adjoin_j_curve_eq_hilbertClassField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:34.899716+00:00
-- url     : https://prove2.me/theorems/0516443d-5515-57b7-a1d6-473b303a1bbd
-- title:
--   Elliptic: adjoin j curve eq hilbert Class Field
-- statement:
--   The Elliptic construction uses the adjoin j curve eq hilbert Class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean#L63-L66

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.adjoin_j_curve_eq_hilbertClassField (E : CMCurve K) :
    K⟮E.curve.j⟯ = hilbertClassField K ℂ := by sorry
