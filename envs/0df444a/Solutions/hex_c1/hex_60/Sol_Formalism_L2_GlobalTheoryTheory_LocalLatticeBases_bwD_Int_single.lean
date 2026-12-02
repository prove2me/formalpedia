-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_Int_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:13:12.43405+00:00
-- url     : https://prove2.me/submissions/6d46c412-b7e6-4fd8-b91d-70724d196db4

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (p q : Fin r) {x : ℂ} (hx : x ∈ O) : bwD_Int O (Matrix.single p q x) := fun a b => by
  rw [Matrix.single_apply]; split_ifs
  · exact hx
  · exact O.zero_mem
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
