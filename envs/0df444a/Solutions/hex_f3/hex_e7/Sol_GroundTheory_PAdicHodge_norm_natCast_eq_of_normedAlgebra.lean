-- Prove2me | solution 1 for GroundTheory.PAdicHodge.norm_natCast_eq_of_normedAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T09:37:57.926626+00:00
-- url     : https://prove2.me/submissions/e2fe5a11-4b9e-479a-a9d9-d6e82a23f8f7

import Mathlib
import Definitions.hex_4b.hex_16.Def_GroundTheory_PAdicHodge_UntiltField
import Definitions.hex_26.hex_b7.Def_GroundTheory_PAdicHodge_UntiltApproxLemmas
import Definitions.hex_a9.hex_f8.Def_GroundTheory_PAdicHodge_UntiltPerfectoid
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_95.hex_58.Def_GroundTheory_PAdicHodge_UntiltApprox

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
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "𝒪C♭" => PreTilt (normInteger C) p
omit [IsUltrametricDist K] [IsUltrametricDist C] [Fact p.Prime] [IsPerfectoidField K p]
  [IsPerfectoidField C p]
namespace GroundTheory.PAdicHodge
theorem _root_.solution : ‖(p : C)‖ = ‖(p : K)‖ := by
  rw [← map_natCast (algebraMap K C), norm_algebraMap']
end GroundTheory.PAdicHodge
