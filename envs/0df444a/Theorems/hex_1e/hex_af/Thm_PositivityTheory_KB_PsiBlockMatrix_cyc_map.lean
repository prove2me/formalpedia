-- Prove2me | Theorems.hex_1e.hex_af.Thm_PositivityTheory_KB_PsiBlockMatrix_cyc_map
-- name    : PositivityTheory.KB.PsiBlockMatrix.cyc_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:55.581459+00:00
-- url     : https://prove2.me/theorems/1eafdc2d-8f23-5265-b349-e1887a3ce28b
-- title:
--   Psi Block Matrix: cyc map
-- statement:
--   The Psi Block Matrix construction uses the cyc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/PrimPush.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/PrimPush.lean#L26-L29

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
import Definitions.hex_c6.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_PrimPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PsiBlockMatrix
variable {G H : Type} [Group G] [Group H]

theorem PositivityTheory.KB.PsiBlockMatrix.cyc_map (hC : SChain) (f : G →* H) {k : ℕ} {w : Chn G (k + 1)} (hw : IsCyc w) :
    IsCyc (cmap f (k + 1) w) := by sorry
