-- Prove2me | Theorems.hex_30.hex_ca.Thm_PositivityTheory_RgUd_T_Nil_BasePf_nhds_one_ball
-- name    : PositivityTheory.RgUd.T.Nil.BasePf.nhds_one_ball
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:09.397132+00:00
-- url     : https://prove2.me/theorems/30cad76f-d383-5f8d-9565-7930470817e8
-- title:
--   Base Pf: nhds one ball
-- statement:
--   The Base Pf construction uses the nhds one ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/IsOpenCball1.lean#L43-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/IsOpenCball1.lean#L43-L68

import Definitions.hex_07.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IntOfSm
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e8.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IsOpenCball1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.BasePf
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Nil.BasePf.nhds_one_ball {U : Set (Matrix (Fin n) (Fin n) k)} (hU : U ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) k)) :
    ∃ γ : (ValueGroupWithZero k)ˣ, ∀ A : Matrix (Fin n) (Fin n) k,
      (∀ i j, valuation k ((A - 1) i j) < γ) → A ∈ U := by sorry
