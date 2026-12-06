-- Prove2me | solution 1 for GlobalTheory.Cong.descOffT_of_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:30.649841+00:00
-- url     : https://prove2.me/submissions/7039f03c-c968-4204-81b4-c8ace91eb7ef

import Mathlib
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_Cong_nonSplitSet_empty
import Theorems.hex_b4.hex_0f.Thm_GlobalTheory_Cong_matchOffT_of_match
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.Cong
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
namespace GlobalTheory.Cong
theorem _root_.solution (h : Desc) : DescOffT := by
  intro E _ _ _ l a hl ha π hπ Z
  obtain ⟨U, hU⟩ := h E l a hl ha π hπ
  exact ⟨∅, nonSplitSet_empty, Finset.disjoint_empty_left Z, U, matchOffT_of_match hU ∅⟩
end GlobalTheory.Cong
