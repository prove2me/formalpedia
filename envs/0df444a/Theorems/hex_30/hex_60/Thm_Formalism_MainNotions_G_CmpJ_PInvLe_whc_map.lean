-- Prove2me | Theorems.hex_30.hex_60.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_whc_map
-- name    : Formalism.MainNotions.G.CmpJ.PInvLe.whc_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:52:46.039566+00:00
-- url     : https://prove2.me/theorems/306021ff-69fb-5c3f-8350-ab9a2169c452
-- title:
--   PInv Le: whc map
-- statement:
--   The PInv Le construction uses the whc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypInvLe.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypInvLe.lean#L110-L115

import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PInvLe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
  Formalism.MainNotions.G.CmpJ.PRankGe
variable {LL Kf : Type} [Field LL] [Field Kf] (e : LL →+* Kf)

theorem Formalism.MainNotions.G.CmpJ.PInvLe.whc_map {σ M : Type} [AddCommMonoid M] [DecidableEq M] (w : σ → M) (n : M) (Q : MvPolynomial σ LL) :
    MvPolynomial.map e (MvPolynomial.weightedHomogeneousComponent w n Q) =
      MvPolynomial.weightedHomogeneousComponent w n (MvPolynomial.map e Q) := by sorry
