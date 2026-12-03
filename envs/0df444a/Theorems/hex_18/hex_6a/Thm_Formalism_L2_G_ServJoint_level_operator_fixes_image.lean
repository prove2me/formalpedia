-- Prove2me | Theorems.hex_18.hex_6a.Thm_Formalism_L2_G_ServJoint_level_operator_fixes_image
-- name    : Formalism.L2.G.ServJoint.level_operator_fixes_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:59.895266+00:00
-- url     : https://prove2.me/theorems/186afae0-6829-5067-8851-9510bdbd1f7b
-- title:
--   Serv Joint: level operator fixes image
-- statement:
--   The Serv Joint construction uses the level operator fixes image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/LevelOperatorFixesImage.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/LevelOperatorFixesImage.lean#L55-L58

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {D : Formalism.BasicNotions.D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn D.what₂.LL G Pl0 T m}

theorem Formalism.L2.G.ServJoint.level_operator_fixes_image {s : ℕ} (hOk : A.fam.Ok s) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb) (t : T)
    (F : Fin ((A.side P ψ Zs).nV t) → D.what₂.LL) :
    (rE D A P ψ t).mulVec ((rV0 D A P ψ t).mulVec F) = (rV0 D A P ψ t).mulVec F := by sorry
