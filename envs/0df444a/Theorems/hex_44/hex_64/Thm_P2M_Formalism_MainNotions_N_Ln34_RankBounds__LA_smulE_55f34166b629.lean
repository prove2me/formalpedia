-- Prove2me | Theorems.hex_44.hex_64.Thm_P2M_Formalism_MainNotions_N_Ln34_RankBounds__LA_smulE_55f34166b629
-- name    : P2M_Formalism_MainNotions_N_Ln34_RankBounds__LA_smulE_55f34166b629
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:05:19.913773+00:00
-- url     : https://prove2.me/theorems/44645d61-afdb-57c5-a5e1-fe821c1cdb2e
-- title:
--   P2 M Formalism Main Notions N Ln34 Rank Bounds  LA smul E 55f34166b629: P2 M Formalism Main Notions N Ln34 Rank Bounds  LA smul E 55f34166b629
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Rank Bounds  LA smul E 55f34166b629 construction uses the P2 M Formalism Main Notions N Ln34 Rank Bounds  LA smul E 55f34166b629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankBounds.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankBounds.lean#L88-L93

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)
variable {W T π' c}

theorem P2M_Formalism_MainNotions_N_Ln34_RankBounds__LA_smulE_55f34166b629 (e : W.EE) (x : LA W T π' c) :
    γLA W T π' c (smulE W T π' c e x) = smulE W T π' c (W.γE W.gamK e) (γLA W T π' c x) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«RankBounds».«γLA_smulE» := P2M_Formalism_MainNotions_N_Ln34_RankBounds__LA_smulE_55f34166b629
