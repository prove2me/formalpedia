-- Prove2me | Theorems.hex_10.hex_f4.Thm_GlobalTheory_Vert_Model_exists_genIso_ker
-- name    : GlobalTheory.Vert.Model.exists_genIso_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:26:42.451273+00:00
-- url     : https://prove2.me/theorems/10f44739-920b-5dc4-a96f-96c35d0202e2
-- title:
--   Model: exists gen Iso ker
-- statement:
--   The Model construction uses the exists gen Iso ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactPairChernRelation.lean#L24-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactPairChernRelation.lean#L24-L62

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_07.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactPairChernRelation
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.Vert.Model.exists_genIso_ker : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (Z : GlobalTheory.Vert.Model O) (A B C A' B' C' : Z.X.Modules) (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (f' : A' ⟶ B') (g' : B' ⟶ C') (hfg' : f' ≫ g' = 0),
    (ShortComplex.mk f g hfg).ShortExact → (ShortComplex.mk f' g' hfg').ShortExact →
    ∀ (s s' : ℕ), GlobalTheory.VB.IsVB C s → GlobalTheory.VB.IsVB C' s' →
    ∀ [A.IsQuasicoherent] [B.IsQuasicoherent] [A'.IsQuasicoherent] [B'.IsQuasicoherent]
    (φB : Z.GenIso B B') (φC : Z.GenIso C C'),
    Z.genRes.map g ≫ φC.hom = φB.hom ≫ Z.genRes.map g' →
    ∃ γ : Z.GenIso A A', γ.hom ≫ Z.genRes.map f' = Z.genRes.map f ≫ φB.hom := by sorry
