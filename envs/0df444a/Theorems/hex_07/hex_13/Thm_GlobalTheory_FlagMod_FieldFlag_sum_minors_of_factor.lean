-- Prove2me | Theorems.hex_07.hex_13.Thm_GlobalTheory_FlagMod_FieldFlag_sum_minors_of_factor
-- name    : GlobalTheory.FlagMod.FieldFlag.sum_minors_of_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:55:14.131991+00:00
-- url     : https://prove2.me/theorems/0713d1ba-3585-5bd2-9a2e-dc987ccf5a5b
-- title:
--   Field Flag: sum minors of factor
-- statement:
--   The Field Flag construction uses the sum minors of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenChartAffineOpenWithin.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenChartAffineOpenWithin.lean#L42-L50

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_22.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenChartAffineOpenWithin
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open Matrix

theorem GlobalTheory.FlagMod.FieldFlag.sum_minors_of_factor {T : Type} [CommRing T] {n m : ℕ} (U : Matrix (Fin n) (Fin m) T)
    (V : Matrix (Fin m) (Fin n) T) (h : V * U = 1) :
    ∑ S : Set.powersetCard (Fin n) m,
      ((U * V).submatrix (GlobalTheory.subsetEnum S) (GlobalTheory.subsetEnum S)).det = 1 := by sorry
