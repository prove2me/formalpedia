-- Prove2me | Theorems.hex_25.hex_77.Thm_PositivityTheory_RgUd_T_LocStepPf_pZ_conj
-- name    : PositivityTheory.RgUd.T.LocStepPf.pZ_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:41.708267+00:00
-- url     : https://prove2.me/theorems/25770dbe-b8f2-537a-a5a3-d463f4773c55
-- title:
--   Loc Step Pf: p Z conj
-- statement:
--   The Loc Step Pf construction uses the p Z conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/LocalContinuity/LocalDescentHolds.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/LocalContinuity/LocalDescentHolds.lean#L31-L45

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_2b.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocalContinuity_LocalDescentHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.LocStepPf
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.T.LocStepPf.pZ_conj (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {g : GL (Fin n) k} (hg : g ∈ Gz Z)
    (x : Matrix (Fin n) (Fin n) k) : pZ Z (g.val * x * g⁻¹.val) = pZ Z x := by sorry
