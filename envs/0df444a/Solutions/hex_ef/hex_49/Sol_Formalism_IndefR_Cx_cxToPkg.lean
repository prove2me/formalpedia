-- Prove2me | solution 1 for Formalism.IndefR.Cx.cxToPkg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:06:08.408171+00:00
-- url     : https://prove2.me/submissions/ef2bd420-47c8-4ee0-acb8-8eaad73fef04

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.IndefR.Cx
theorem _root_.solution {Bs : DefBase K} {A : DefAmb Bs} {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (X : CxData A)
    (Y : CxData.CxCol (fc := fc) X) (C CH : ℝ) (hL : X.CxLinks cr Y C CH) (hW : ∀ b, (lv (fc X.zs) b).WF) :
    Nonempty (IndefPkg A fc C CH) := ⟨cxPkg cr X Y C CH hL hW⟩
end Formalism.IndefR.Cx
