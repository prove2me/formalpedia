-- Prove2me | Theorems.hex_37.hex_cf.Thm_GlobalTheory_FlagPairChain_adj_ofIso
-- name    : GlobalTheory.FlagPairChain.adj_ofIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:07:02.313607+00:00
-- url     : https://prove2.me/theorems/37cfd0b5-a2ec-56f5-bda3-b935defcf0c4
-- title:
--   Flag Pair Chain: adj of Iso
-- statement:
--   The Flag Pair Chain construction uses the adj of Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L43-L48

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_71.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompatStatement
import Definitions.hex_c4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormal
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_65.hex_2c.Thm_GlobalTheory_Weight_StrictPos_ofIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.FlagPairChain
open GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.FlagChain GlobalTheory.FlagPairExists
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.FlagPairChain.adj_ofIso {Z : Model O} {E E' E₁ E₁' : Z.X.Modules} {φ : Z.GenIso E E'}
    {φ₁ : Z.GenIso E₁ E₁'} {N : ℕ} {P Q : FlagPair φ N} (e : E ≅ E₁) (e' : E' ≅ E₁')
    (h : φ.hom ≫ Z.genRes.map e'.hom = Z.genRes.map e.hom ≫ φ₁.hom) (hPQ : FlagPair.Adj P Q) :
    FlagPair.Adj (ofIso P e e' h) (ofIso Q e e' h) := by sorry
