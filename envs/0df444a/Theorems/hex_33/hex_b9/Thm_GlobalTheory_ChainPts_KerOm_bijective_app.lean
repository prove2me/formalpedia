-- Prove2me | Theorems.hex_33.hex_b9.Thm_GlobalTheory_ChainPts_KerOm_bijective_app
-- name    : GlobalTheory.ChainPts.KerOm.bijective_app
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:21:14.28548+00:00
-- url     : https://prove2.me/theorems/33b98650-15be-5e5a-a64b-a57168fb3d8d
-- title:
--   Ker Om: bijective app
-- statement:
--   The Ker Om construction uses the bijective app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharPDual.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharPDual.lean#L194-L205

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDual
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_28.hex_15.Thm_GlobalTheory_AbLaw_LbSheafModel_bijective_app
import Theorems.hex_f6.hex_0b.Thm_GlobalTheory_ChainPts_FrameNorm_valF_eq_valHom
import Theorems.hex_c4.hex_0c.Thm_GlobalTheory_ChainPts_FrameNorm_valHom_resG
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.KerOm
open GlobalTheory.VB (IsFrame IsVB)
open GlobalTheory.Twist (resM_resM app_resM resM_smul)
open GlobalTheory.ChainPts.FrameNorm (valHom valF_eq_valHom valHom_resG)

theorem GlobalTheory.ChainPts.KerOm.bijective_app {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
    {F' F : B.X.Modules} (ψ : F' ⟶ F) [IsIso (B.genRes.map ψ)] {V : B.X.Opens} (hV : V ≤ B.gen) :
    Function.Bijective (ψ.app V) := by sorry
