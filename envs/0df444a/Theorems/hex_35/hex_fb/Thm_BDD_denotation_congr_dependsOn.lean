-- Prove2me | Theorems.hex_35.hex_fb.Thm_BDD_denotation_congr_dependsOn
-- name    : BDD.denotation_congr_dependsOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T07:22:23.937803+00:00
-- url     : https://prove2.me/theorems/35fbf1a4-bb82-417e-a202-a624be41f550
-- title:
--   BDD: denotation congr depends On
-- statement:
--   The BDD construction uses the denotation congr depends On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/eshelyaron/lean4-bdd/blob/89a95e2b6ff2873d8f4bfd704909fe58f5b0472b/Bdd/BDD.lean#L122-L139
-- source:
--   https://github.com/eshelyaron/lean4-bdd/blob/89a95e2b6ff2873d8f4bfd704909fe58f5b0472b/Bdd/BDD.lean#L122-L139

import Definitions.hex_74.hex_81.Def_Bdd_Reduce
import Definitions.hex_b8.hex_3a.Def_Bdd_Apply
import Definitions.hex_6d.hex_2f.Def_Bdd_Relabel
import Definitions.hex_fa.hex_14.Def_Bdd_Choice
import Definitions.hex_c4.hex_51.Def_Bdd_Restrict
import Definitions.hex_de.hex_83.Def_Bdd_Evaluate
import Definitions.hex_38.hex_d8.Def_Bdd_Sim
import Definitions.hex_d8.hex_5d.Def_Bdd_Size
import Definitions.hex_32.hex_c0.Def_Bdd_Count
import Definitions.hex_8a.hex_57.Def_Bdd_BDD
set_option autoImplicit true
attribute [local implicit_reducible] OBdd Bdd.Ordered Lift.olift Relabel.orelabel Reduce.oreduce
open BDD
attribute [local implicit_reducible] lift
attribute [local implicit_reducible] denotation

theorem BDD.denotation_congr_dependsOn {B : BDD}
    {I : Vector Bool n} {J : Vector Bool m} {hn : B.nvars ≤ n} {hm : B.nvars ≤ m} :
    (∀ i : Nary.Dependency B.denotation', I[i.val] = J[i.val]) →
    B.denotation hn I = B.denotation hm J := by sorry
