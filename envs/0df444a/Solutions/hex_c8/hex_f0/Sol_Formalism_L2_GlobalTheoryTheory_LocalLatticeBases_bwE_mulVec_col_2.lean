-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_mulVec_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:08:16.172485+00:00
-- url     : https://prove2.me/submissions/92055a73-b0d2-4e1e-93dd-5303bd9fe59f

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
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
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
theorem solution {n : ℕ} (A B : Matrix (Fin n) (Fin n) D.host.E) (a k : Fin n) :
    (A *ᵥ fun r => B r k) a = (A * B) a k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
