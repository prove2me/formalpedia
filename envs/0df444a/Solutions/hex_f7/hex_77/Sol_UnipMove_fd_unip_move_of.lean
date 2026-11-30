-- Prove2me | solution 1 for UnipMove.fd_unip_move_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:38:20.252509+00:00
-- url     : https://prove2.me/submissions/87a8bb9a-8747-41ae-87df-a344ea1c9845

import Definitions.hex_9c.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_TopOf
import Definitions.hex_85.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_KatoNormRelationTamePrime
import Definitions.hex_a1.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_AprojEqZeroOfUz
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_bb.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_SDual
import Definitions.hex_b6.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermSmulLeft
import Definitions.hex_0c.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_BotMulVecExt
import Definitions.hex_d2.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_Assemble
import Theorems.hex_cf.hex_de.Thm_UnipMove_epsilonZero_pos
import Theorems.hex_85.hex_83.Thm_UnipMove_final_numerical_inequalities
import Theorems.hex_b3.hex_1c.Thm_UnipMove_kato_norm_relation_tame_prime
import Theorems.hex_b0.hex_1d.Thm_UnipMove_radius_pos_le_tenth
import Theorems.hex_7e.hex_6b.Thm_UnipMove_sCmp_of
import Theorems.hex_cd.hex_71.Thm_UnipMove_sDelta_of
import Theorems.hex_c8.hex_2f.Thm_UnipMove_sDual
import Theorems.hex_1b.hex_7d.Thm_UnipMove_sEmb
import Theorems.hex_4a.hex_8e.Thm_UnipMove_sExt
import Theorems.hex_c8.hex_5e.Thm_UnipMove_sFlagMap
import Theorems.hex_ef.hex_7d.Thm_UnipMove_sGraph
import Theorems.hex_d0.hex_bc.Thm_UnipMove_sMajFlag
import Theorems.hex_d6.hex_1a.Thm_UnipMove_sSplit
import Theorems.hex_92.hex_c2.Thm_UnipMove_top_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnipMove
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace UnipMove
theorem _root_.solution (hm : SMajXZ E) : ShortVectorBound (E := E) → UnitaryComplementMove (E := E) →
    ReducedFrameDomainCovering (E := E) → IsotropicCoefficientSplitting (E := E) → NoShortVectorLowerBound (E := E) →
    UnitaryUnipotentMove (E := E) := fun h4 h2i h2ii h5 h6 =>
  top_of sEmb radius_pos_le_tenth kato_norm_relation_tame_prime final_numerical_inequalities epsilonZero_pos (sCmp_of hm) sMajFlag sFlagMap sGraph sSplit
    (sDelta_of sEmb sExt sDual h5 h6) h4 h2i h2ii
end UnipMove
