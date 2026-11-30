-- Prove2me | Theorems.hex_30.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_X_some_eq_50fe368668bc
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_X_some_eq_50fe368668bc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:47.243126+00:00
-- url     : https://prove2.me/theorems/30d0c283-9fc5-54fa-9294-02b22d6835c0
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section X some eq 50fe368668bc: P2 M Ground Theory Heights  Heights Linear Prime Section X some eq 50fe368668bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section X some eq 50fe368668bc construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section X some eq 50fe368668bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L100-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L100-L135

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_X_some_eq_50fe368668bc {m : ℕ} (M : T → Fin m → k) (hM : LinFormsIndep M) (j : Fin m) :
    ∃ c : T → k, (X (some j) : MvPolynomial (Option (Fin m)) k) = ∑ t, C (c t) * ellForm M t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«X_some_eq» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_X_some_eq_50fe368668bc
