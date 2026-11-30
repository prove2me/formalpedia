-- Prove2me | Theorems.hex_43.hex_22.Thm_PositivityTheory_KB_PsiBlockMatrix_prim_push
-- name    : PositivityTheory.KB.PsiBlockMatrix.prim_push
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:15.68319+00:00
-- url     : https://prove2.me/theorems/43229e05-2130-5048-ac89-1a0298484317
-- title:
--   Psi Block Matrix: prim push
-- statement:
--   The Psi Block Matrix construction uses the prim push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/PrimPush.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveSubmatrices/PrimPush.lean#L31-L36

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

theorem PositivityTheory.KB.PsiBlockMatrix.prim_push (hC : SChain) (φ : G × G →* H) {k : ℕ} {z : Chn G (k + 1)} (hz : IsPrim z) :
    IsBd (cmap (φ.comp ((MonoidHom.id G).prod (MonoidHom.id G))) (k + 1) z -
      cmap (φ.comp (MonoidHom.inl G G)) (k + 1) z - cmap (φ.comp (MonoidHom.inr G G)) (k + 1) z) := by sorry
