-- Prove2me | solution 1 for GlobalTheory.T.exists_eigenChart_affineOpen_within
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:30:30.454325+00:00
-- url     : https://prove2.me/submissions/3c2c05f1-c608-4221-a4bb-333af310ca59

import Mathlib
import Definitions.hex_22.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenChartAffineOpenWithin
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_74.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenChartAffineOpenWithinStatement
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_FlagMod_FieldFlag_exists_eCh_le
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (p : Proj (RingHom.id c.F)) (M : GChart Y) (x : Y.X), x ∈ M.U → ∀ W : Y.X.Opens, x ∈ W → ∃ k : ECh Y p, k.M = M ∧ x ∈ k.V ∧ IsAffineOpen k.V ∧ k.V ≤ W := by
  first | exact @GlobalTheory.FlagMod.FieldFlag.exists_eCh_le | exact GlobalTheory.FlagMod.FieldFlag.exists_eCh_le | (intros; apply GlobalTheory.FlagMod.FieldFlag.exists_eCh_le <;> assumption)
end _root_.GlobalTheory.T
