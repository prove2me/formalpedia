-- Prove2me | Theorems.hex_27.hex_0e.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_multideg_single__6c4dc673ce18
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_multideg_single__6c4dc673ce18
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:49:37.280394+00:00
-- url     : https://prove2.me/theorems/270ecda7-cbdc-5368-8ace-cd0e190e3d2f
-- title:
--   P2 M Formalism Main Notions Column Systems Pf multideg single  6c4dc673ce18: P2 M Formalism Main Notions Column Systems Pf multideg single  6c4dc673ce18
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf multideg single  6c4dc673ce18 construction uses the P2 M Formalism Main Notions Column Systems Pf multideg single  6c4dc673ce18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L42-L48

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
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_multideg_single__6c4dc673ce18 [DecidableEq ι] (a : ι) (c : Fin n) (k : ℕ) (i : ι) :
    multideg (Finsupp.single (a, c) k) i = if i = a then k else 0 := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«multideg_single'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_multideg_single__6c4dc673ce18
