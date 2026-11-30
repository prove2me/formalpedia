-- Prove2me | solution 1 for Formalism.L2.G.Model.rel_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:22.679296+00:00
-- url     : https://prove2.me/submissions/e4813be3-9356-442b-85d6-e54137044297

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_c3.hex_8e.Thm_Formalism_L2_G_Model_rel_one
import Theorems.hex_7a.hex_20.Thm_Formalism_L2_G_Model_rel_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution {u : Module.End K (VK K k ν)} {U : Module.End K (PK K k)} (h1 : Rel u U) (j : ℕ) :
    Rel (u ^ j) (U ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact rel_one
  | succ j ih => rw [pow_succ, pow_succ]; exact rel_mul ih h1
end Formalism.L2.G.Model
