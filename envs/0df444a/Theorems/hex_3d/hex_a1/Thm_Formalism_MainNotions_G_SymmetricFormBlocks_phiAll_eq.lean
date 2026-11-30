-- Prove2me | Theorems.hex_3d.hex_a1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_phiAll_eq
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.phiAll_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:00:02.018181+00:00
-- url     : https://prove2.me/theorems/3da14d04-ebeb-56c0-9101-02778f36c98b
-- title:
--   Symmetric Form Blocks: phi All eq
-- statement:
--   The Symmetric Form Blocks construction uses the phi All eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestPlusOf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestPlusOf.lean#L21-L24

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.phiAll_eq (j : Fin G.T.t → ℕ) (jp : ℕ) :
    G.phiAll p (r := r) j jp =
      Formalism.GM.tiePhi (fun c => Sum.inl (Fin.castSucc G.uPos, c)) (fun c => Formalism.GM.M.xiVar N r G.T.t c)
        (G.LL.deg G.uPos - jp) (G.B - jp) G.zPlus ∘ₗ phisB p (r := r) G j jp := by sorry
