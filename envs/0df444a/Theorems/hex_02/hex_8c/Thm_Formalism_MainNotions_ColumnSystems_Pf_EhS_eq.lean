-- Prove2me | Theorems.hex_02.hex_8c.Thm_Formalism_MainNotions_ColumnSystems_Pf_EhS_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.EhS_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:30:51.752709+00:00
-- url     : https://prove2.me/theorems/028c169c-f1cf-5b29-aad2-c681d5d36d4e
-- title:
--   Pf: Eh S eq
-- statement:
--   The Pf construction uses the Eh S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L168-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L168-L182

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]
variable (O) (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (mu : ℝ) (b' : SegBlock s r)

theorem Formalism.MainNotions.ColumnSystems.Pf.EhS_eq (l : Fin S.t) :
    EhS O r S l =
      X (scalZ (2 * s + 1) r S.t (Fin.castSucc l)) * X (scalS (2 * s + 1) r S.t (Fin.castSucc l)) +
        rename (chainEmb (2 * s + 1) r S.t) (pairU (KK O) r S l) := by sorry
