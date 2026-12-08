-- Prove2me | Theorems.hex_16.hex_87.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:13:33.102607+00:00
-- url     : https://prove2.me/theorems/16871aa2-d087-500c-824c-61e052b998d4
-- title:
--   P2 M Formalism Main Notions Column Systems Pf int Pol mul  3be4286d3b10: P2 M Formalism Main Notions Column Systems Pf int Pol mul  3be4286d3b10
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf int Pol mul  3be4286d3b10 construction uses the P2 M Formalism Main Notions Column Systems Pf int Pol mul  3be4286d3b10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L107-L112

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

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10 {σ : Type} {x y : MvPolynomial σ (KK O)} (hx : x ∈ IntPol O σ) (hy : y ∈ IntPol O σ) :
    x * y ∈ IntPol O σ := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«intPol_mul'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10
