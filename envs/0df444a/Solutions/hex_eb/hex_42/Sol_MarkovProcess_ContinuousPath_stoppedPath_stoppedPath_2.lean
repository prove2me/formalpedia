-- Prove2me | solution 2 for MarkovProcess.ContinuousPath.stoppedPath_stoppedPath
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:10:22.435585+00:00
-- url     : https://prove2.me/submissions/bf97303f-891f-4404-8bad-51ce729e1d36

import Definitions.hex_5f.hex_a9.Def_MarkovProcess_V3H_Path_Basic_736b8012
import Definitions.hex_dc.hex_d1.Def_MarkovProcess_V3H_Path_Stopping_15bd9e0d
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Deterministic stopping of continuous paths

This file defines stopping a continuous path at a fixed deterministic time. It proves only
topological and Borel-measurability properties of this operation; it introduces no stopping
times or stochastic laws.
-/

namespace MarkovProcess

namespace ContinuousPath

variable {alpha : Type*} [TopologicalSpace alpha]





















end ContinuousPath

end MarkovProcess


open MarkovProcess
open MarkovProcess.ContinuousPath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Deterministic stopping of continuous paths

This file defines stopping a continuous path at a fixed deterministic time. It proves only
topological and Borel-measurability properties of this operation; it introduces no stopping
times or stochastic laws.
-/



variable {alpha : Type*} [TopologicalSpace alpha]



















open MarkovProcess.ContinuousPath in

@[simp]
theorem solution (S T : NNReal) (omega : ContinuousPath alpha) :
    stoppedPath S (stoppedPath T omega) = stoppedPath (min S T) omega := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
