-- Prove2me | solution 1 for Formalism.L2.DIV.ColRec3.face_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:01.397435+00:00
-- url     : https://prove2.me/submissions/781ce245-ef9e-4f34-915f-e0d169183978

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 X.K G Pl0 I0 Ty T m} {P1 : Subgroup G} {ψ1 : P1 →* X.Kˣ}
namespace Formalism.L2.DIV
namespace ColRec3
theorem _root_.solution (c : ColRec3 X A3 P1 ψ1) (Zs : DefSub A3.fam3.amb3) (x : c.Mem) (t : A3.fam3.base3.Tup) :
    (c.face Zs).Pt x t = colPer c.hX (c.hP t) c.Xg (c.ker t x) (c.hF t x) (c.hL t) (c.ev Zs t) := rfl
end ColRec3
end Formalism.L2.DIV
