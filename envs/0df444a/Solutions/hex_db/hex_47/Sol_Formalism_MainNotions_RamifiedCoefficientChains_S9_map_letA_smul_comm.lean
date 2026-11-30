-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.map_letA_smul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:29.532343+00:00
-- url     : https://prove2.me/submissions/acbdbda5-c4d4-402a-b2f3-30471f827d6f

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_6e.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInvariantPreimageAverage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (a : LetA O n)
    (x : W.DD T₁) : W.map F (a • x) = a • W.map F x := by
  first
  | exact map_smul (W.map F) a x
  | exact LinearMap.map_smul_of_tower (W.map F) a x
  | (rw [← algebraMap_smul W.EE a x, map_smul, algebraMap_smul])
end Formalism.MainNotions.RamifiedCoefficientChains.S9
