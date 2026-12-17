-- Prove2me | Theorems.hex_14.hex_b7.Thm_GlobalTheory_Vert_Model_FlagPair_GrAgree_grIso_comm
-- name    : GlobalTheory.Vert.Model.FlagPair.GrAgree.grIso_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:58.607205+00:00
-- url     : https://prove2.me/theorems/14b7272b-4094-58d1-894a-45fedd0bfdf4
-- title:
--   Gr Agree: gr Iso comm
-- statement:
--   The Gr Agree construction uses the gr Iso comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairMorphismCompatibility.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairMorphismCompatibility.lean#L15-L26

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_28.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassIsoInvariantStatement
import Definitions.hex_42.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairMorphismCompatibility
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.FlagPair GlobalTheory.Vert.Model.FlagPair.GrAgree
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : GlobalTheory.Vert.Model O}

theorem GlobalTheory.Vert.Model.FlagPair.GrAgree.grIso_comm {E E' G G' : Z.X.Modules} {φ : Z.GenIso E E'} {χ : Z.GenIso G G'} {N M : ℕ}
    (P : GlobalTheory.Vert.Model.FlagPair φ N) (Q : GlobalTheory.Vert.Model.FlagPair χ M)
    (k : Fin N) (i : Fin M) (m : P.fl.F k.succ ⟶ Q.fl.F i.succ)
    (m' : P.fl'.F k.succ ⟶ Q.fl'.F i.succ) (u : P.fl.gr k ≅ Q.fl.gr i)
    (u' : P.fl'.gr k ≅ Q.fl'.gr i)
    (hg : Z.genRes.map m ≫ (Q.gen i.succ).hom = (P.gen k.succ).hom ≫ Z.genRes.map m')
    (hu : P.fl.π k ≫ u.hom = m ≫ Q.fl.π i) (hu' : P.fl'.π k ≫ u'.hom = m' ≫ Q.fl'.π i) :
    (P.grIso k).hom ≫ Z.genRes.map u'.hom = Z.genRes.map u.hom ≫ (Q.grIso i).hom := by sorry
