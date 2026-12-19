-- Prove2me | Theorems.hex_34.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_annRes_of_mult_eq_zero
-- name    : GroundTheory.PAdicHodge.TeichLift.isUnit_annRes_of_mult_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:16.779312+00:00
-- url     : https://prove2.me/theorems/340a7e44-2a48-5f60-ae54-4c032cd5e4b4
-- title:
--   Teich Lift: is Unit ann Res of mult eq zero
-- statement:
--   The Teich Lift construction uses the is Unit ann Res of mult eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L291-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L291-L366

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.isUnit_annRes_of_mult_eq_zero (v : T.Ann ρ0 σ0) (c : T.Econ ρ0)
    (hc : ∀ r, T.annNorm ρ0 σ0 r (v - T.coeAnn c) < T.annNorm ρ0 σ0 r v)
    {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) < ρ0) (hs : (σ0 : ℝ) ≤ σ1)
    (hm : ∀ s : ℝ, (σ1 : ℝ) ≤ s → s ≤ ρ1 → T.mult (c : T.RobbaExt ρ0) s = 0) :
    IsUnit (T.annRes h.le hs v) := by sorry
