-- Prove2me | Theorems.hex_05.hex_40.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ__A_mul__9dcc0f8c57b3
-- name    : P2M_Formalism_MainNotions_N_Ln34_MQ__A_mul__9dcc0f8c57b3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:23.542409+00:00
-- url     : https://prove2.me/theorems/05409e07-58e6-409e-b52f-d8abb4a64799
-- title:
--   P2 M Formalism Main Notions N Ln34 MQ  A mul  9dcc0f8c57b3: P2 M Formalism Main Notions N Ln34 MQ  A mul  9dcc0f8c57b3
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MQ  A mul  9dcc0f8c57b3 construction uses the P2 M Formalism Main Notions N Ln34 MQ  A mul  9dcc0f8c57b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfB.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfB.lean#L88-L91

import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_5b.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_MQ__A_mul__9dcc0f8c57b3 (g h : W.Gam) (a : LetA O n) : W.γA (g * h) a = W.γA g (W.γA h a) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MQ».«γA_mul'» := P2M_Formalism_MainNotions_N_Ln34_MQ__A_mul__9dcc0f8c57b3
