-- Prove2me | Theorems.hex_2f.hex_f1.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__pull_coord_d800b4ac2228
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__pull_coord_d800b4ac2228
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:08:11.284126+00:00
-- url     : https://prove2.me/theorems/2ff1f168-c5a8-52c6-a6d8-40a206979ca9
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  pull coord d800b4ac2228: P2 M Formalism Main Notions N Ln34 framepf  pull coord d800b4ac2228
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  pull coord d800b4ac2228 construction uses the P2 M Formalism Main Notions N Ln34 framepf  pull coord d800b4ac2228 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfPhi.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfPhi.lean#L49-L66

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} (Bs : FramepfBas W T)

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__pull_coord_d800b4ac2228 {y : W.DD T}
    (hy : y ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T)))) :
    ∃ a : Fin Bs.r → LetA O n, y = ∑ k, a k • W.φD T (Bs.b k) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_φpull_coord» := P2M_Formalism_MainNotions_N_Ln34_framepf__pull_coord_d800b4ac2228
