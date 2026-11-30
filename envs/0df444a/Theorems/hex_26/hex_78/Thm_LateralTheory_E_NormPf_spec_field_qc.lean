-- Prove2me | Theorems.hex_26.hex_78.Thm_LateralTheory_E_NormPf_spec_field_qc
-- name    : LateralTheory.E.NormPf.spec_field_qc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:37.855313+00:00
-- url     : https://prove2.me/theorems/26787380-2274-5fd2-a0e2-97894524bcaf
-- title:
--   Norm Pf: spec field qc
-- statement:
--   The Norm Pf construction uses the spec field qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization.lean#L15-L18

import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf

theorem LateralTheory.E.NormPf.spec_field_qc (K : Type) [Field K] {W : Scheme.{0}} (g : Spec (CommRingCat.of K) ⟶ W) : QuasiCompact g := by sorry
