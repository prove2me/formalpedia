-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archPart_mem_archCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:30.620537+00:00
-- url     : https://prove2.me/submissions/302a371a-9d02-46ea-ae75-92fdfd5998a1

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {k : AdelicGLn.AdelicGL K n} (hk : k ∈ maxCompact) :
    archPart k ∈ archCompact K n :=
  infEmb_archPart_mem_maxCompact hk
end GroundTheory.Automorphic.AutomorphicForm
