-- Prove2me | solution 1 for GlobalTheory.Core.Cls.IsTrue.ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:00:58.507+00:00
-- url     : https://prove2.me/submissions/693917e3-f743-4df8-9f62-f64a88546bd9

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TrueColumnTupleTrivialEqOne
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Theorems.hex_4d.hex_da.Thm_GlobalTheory_Core_Cls_IsTrueWith_ind
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Cls
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Core.Cls
namespace IsTrue
theorem _root_.solution {R : ∀ D : D7, Obj D → Prop}
    (h : ∀ K B f T (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)), TruePt K w Z O → R (w.D Z) O)
    {D : D7} {O : Obj D} (hD : IsTrue D O) : R D O :=
  IsTrueWith.ind (fun K B f T w Z O p _ => h K B f T w Z O p) hD
end IsTrue
end GlobalTheory.Core.Cls
