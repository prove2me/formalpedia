-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.Lifts.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:39.891046+00:00
-- url     : https://prove2.me/submissions/127e5cad-115d-44a8-80f7-84827bc3a3ff

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
namespace Formalism.L2.Col.GSDBC
namespace Lifts
theorem _root_.solution {A' B' : Module.End L S'.EqFun} {A B : Module.End K S.EqFun} (hA : b.Lifts A' A) (hB : b.Lifts B' B) :
    b.Lifts (A' * B') (A * B) := by
  intro φ
  show A' (B' (b.lift φ)) = b.lift (A (B φ))
  rw [hB φ, hA]
end Lifts
end Formalism.L2.Col.GSDBC
