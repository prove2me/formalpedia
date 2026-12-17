-- Prove2me | Theorems.hex_1b.hex_84.Thm_GlobalTheory_Desc_Spread_exists_open
-- name    : GlobalTheory.Desc.Spread.exists_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:13:34.470794+00:00
-- url     : https://prove2.me/theorems/1b843851-1f55-551f-835e-986c462f0751
-- title:
--   Spread: exists open
-- statement:
--   The Spread construction uses the exists open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSmoothGroupOverNbhd.lean#L183-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSmoothGroupOverNbhd.lean#L183-L258

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_60.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldPt
import Definitions.hex_cb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatFactorThroughLocalSchemeStatement
import Definitions.hex_04.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenOfSaturatedLocalSchemeBaseChangeStatement
import Definitions.hex_a1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackOfOpenBaseChangeEqPreimageStatement
import Definitions.hex_51.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAwayOfAtPrimeStatement
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothNhdsOfSmoothOverLocalSchemeStatement
import Definitions.hex_fb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpUnitsAndInversesAgreeOfLawsAgreeStatement
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGrpLawAgreesWithAbelianSchemeLawStatement
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFiniteTypeNearGenerisationOfPointStatement
import Definitions.hex_46.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMorphismToLocalSchemeStatement
import Definitions.hex_14.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadMorphismBasicOpenAgreeFlatStatement
import Definitions.hex_73.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjOfLawUnitInverseAgreeAwayStatement
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSmoothGroupOverNbhd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_KTrivGlob_exists_open
import Theorems.hex_96.hex_32.Thm_GlobalTheory_SecLift_exists_open
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_TorusImage_exists_open
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_d6.hex_d4.Thm_GlobalTheory_ZJ_GenericSplit_exists_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.Spread

theorem GlobalTheory.Desc.Spread.exists_open (σ : Setup) (E : Emb σ) (hC : σ.Common) (x : Sp σ.R)
    (ξ' : Sp (σ.C x).R ⟶ Spec ((Sp σ.R).presheaf.stalk x)) (hξ : ξ' ≫ (Sp σ.R).fromSpecStalk x = spMap (σ.ρ x))
    [Flat ξ'] [Surjective ξ'] [QuasiCompact ξ'] :
    ∃ V : E.P.Opens, Smooth (V.ι ≫ E.p) ∧ QuasiCompact (V.ι ≫ E.p) ∧ Set.range E.ιA ⊆ (V : Set E.P) ∧
      (∀ w, pullback.fst E.p (spMap (σ.ρ x)) w ∈ E.U → pullback.fst E.p (spMap (σ.ρ x)) w ∈ V) ∧
      ∃ e : (σ.C x).G.left ⟶ V.toScheme, e ≫ V.ι = E.emb x ∧ IsPullback e (σ.C x).G.hom (V.ι ≫ E.p) (spMap (σ.ρ x)) := by sorry
