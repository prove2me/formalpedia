-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.mem_normOneGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:55:00.965675+00:00
-- url     : https://prove2.me/submissions/6cffe50f-b76e-41b1-a7cd-4e20c5bcc6ba

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_ae.hex_2a.Thm_GroundTheory_Global_IdeleGroup_mem_normOneSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {g : AdelicGLn.AdelicGL K n} :
    g ∈ normOneGL K n ↔ (ideleModule K (AdelicGLn.det K n g) : ℝ) = 1 :=
  mem_normOneSubgroup
end GroundTheory.Automorphic.Reduction
