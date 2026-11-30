-- Prove2me | Theorems.hex_14.hex_6a.Thm_MarkovProcess_DenseTimePath_pullbackAddFinset_apply
-- name    : MarkovProcess.DenseTimePath.pullbackAddFinset_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T08:31:55.60852+00:00
-- url     : https://prove2.me/theorems/146a941c-b2be-48a5-b350-e4bf28661d44
-- title:
--   MarkovProcess: pullbackAddFinset_apply
-- statement:
--   Source-faithful Lean theorem from Scott Armstrong's MarkovProcess formalisation. The exact hypotheses and mathematical conclusion appear in the formal statement.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_a6.hex_35.Def_MarkovProcess_V3H_DenseTime_Shift_b3e2f7d9
import Definitions.hex_51.hex_d0.Def_MarkovProcess_V3H_FiniteTime_DenseTimeFiniteShift_11c70184
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite-coordinate shifts on dense-time paths

Addition by a dense time transports finite sets of dense-time coordinates injectively.  This file
provides the resulting coordinate equivalence and relates restriction after shifting a dense-time
path to restriction on the translated finite set.  It makes no probability-law or Markov claim.
-/

namespace MarkovProcess

noncomputable section

namespace DenseTime









end DenseTime

namespace DenseTimePath

variable {alpha : Type*}





variable [MeasurableSpace alpha]





end DenseTimePath
end
end MarkovProcess


open MarkovProcess
open MarkovProcess.DenseTimePath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite-coordinate shifts on dense-time paths

Addition by a dense time transports finite sets of dense-time coordinates injectively.  This file
provides the resulting coordinate equivalence and relates restriction after shifting a dense-time
path to restriction on the translated finite set.  It makes no probability-law or Markov claim.
-/





variable {alpha : Type*}



open MarkovProcess.DenseTimePath in
@[simp]

theorem MarkovProcess.DenseTimePath.pullbackAddFinset_apply (s : DenseTime) (I : Finset DenseTime)
    (path : DenseTime.addFinset s I → alpha) (t : I) :
    pullbackAddFinset s I path t = path (DenseTime.addFinsetEquiv s I t) := by sorry
