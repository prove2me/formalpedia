-- Prove2me | Theorems.hex_13.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_eq_sum_mon_30970fe59863
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_eq_sum_mon_30970fe59863
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:12.827493+00:00
-- url     : https://prove2.me/theorems/1301e84b-9d39-5aa9-a9ee-88d40698168a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval eq sum mon 30970fe59863: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval eq sum mon 30970fe59863
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval eq sum mon 30970fe59863 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite eval eq sum mon 30970fe59863 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L413-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L413-L424

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_eq_sum_mon_30970fe59863 {h : MRingOver ℂ ι} {D : K → ℕ} (hh : IsMultiHomog h D) (z : (Σ k, ι k) → ℂ) :
    eval z h = ∑ ν : Mon (ι := ι) D, coeff ν.1 h * eval z (monomial ν.1 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«eval_eq_sum_mon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_eq_sum_mon_30970fe59863
