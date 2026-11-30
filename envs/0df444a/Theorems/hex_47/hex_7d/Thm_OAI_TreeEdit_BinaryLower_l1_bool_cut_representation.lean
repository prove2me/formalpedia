-- Prove2me | Theorems.hex_47.hex_7d.Thm_OAI_TreeEdit_BinaryLower_l1_bool_cut_representation
-- name    : OAI.TreeEdit.BinaryLower.l1_bool_cut_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:44:45.408086+00:00
-- url     : https://prove2.me/theorems/477d9c0b-36ac-4a62-a9e6-2464fb818b4d
-- title:
--   Cut decomposition of finite subsets of l1
-- statement:
--   A cut of a finite set $S$ is a map $C:S\to\{0,1\}$ with cut distance $d_C(x,y)=|C(x)-C(y)|$; it is constant if it takes one value. For every map $F:S\to\ell_1$ from a finite set there are weights $a(C)\ge0$ on cuts of $S$, vanishing on constant cuts, with
--   $$
--   \|F(x)-F(y)\|_1=\sum_Ca(C)\,d_C(x,y)\quad\text{and}\quad\sum_Ca(C)\le\frac12\sum_{x,y}\|F(x)-F(y)\|_1 .
--   $$
--
--   Finite subsets of $\ell_1$ are exactly the nonnegative combinations of cut pseudometrics.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/FiniteDisplacement.lean#L26-L72

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
open scoped BigOperators

theorem OAI.TreeEdit.BinaryLower.l1_bool_cut_representation {S : Type*} [Fintype S] [DecidableEq S]
    (F : S → RealL1) :
    ∃ a : (S → Bool) → ℝ, (∀ C, 0 ≤ a C) ∧
      (∀ x y, ‖F x - F y‖ = ∑ C, a C * BoolCuts.cutDistance C x y) ∧
      a (fun _ => false) = 0 ∧ a (fun _ => true) = 0 ∧
      (∑ C, a C) ≤ (∑ p : S × S, ‖F p.1 - F p.2‖) / 2 := by sorry
