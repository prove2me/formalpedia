-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:13:27.929836+00:00
-- url     : https://prove2.me/submissions/bff5058a-7c66-4eae-9963-2b340370723c

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Theorems.hex_c4.hex_63.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_mul
import Theorems.hex_23.hex_62.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_one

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}
namespace Formalism.MainNotions.N.Ln34.MQ
theorem _root_.solution (π' : LetA O n) (c : ZMod n) (u : W.EEˣ) (x : LA W T π' c) :
    smulE W T π' c ((u⁻¹ : W.EEˣ) : W.EE) (smulE W T π' c (u : W.EE) x) = x := by
  rw [← smulE_mul, Units.inv_mul, smulE_one]
end Formalism.MainNotions.N.Ln34.MQ
