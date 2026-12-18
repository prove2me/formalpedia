-- Prove2me | Theorems.hex_40.hex_cf.Thm_GlobalTheory_PreLift_prelift
-- name    : GlobalTheory.PreLift.prelift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:47:09.870671+00:00
-- url     : https://prove2.me/theorems/40cf8aa5-d58c-5aaf-8c0e-d1f98fa69d7c
-- title:
--   Pre Lift: prelift
-- statement:
--   The Pre Lift construction uses the prelift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaleIsPullDeg.lean#L129-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaleIsPullDeg.lean#L129-L151

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricDataComparePolarisedUpToFunction
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_73.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
import Definitions.hex_bc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselSmoothSectionLiftStatement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleEvenBimultExistsStatement
import Definitions.hex_eb.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaleIsPullDeg
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.PreLift
open GlobalTheory.ArcPull GlobalTheory.ArcQ

theorem GlobalTheory.PreLift.prelift : ∀ (R₁ R : Type) [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁] [IsNoetherianRing R₁] [CommRing R] [IsDomain R] [IsLocalRing R], IsAdicComplete (maximalIdeal R₁) R₁ → ∀ π : R₁ →+* R, Function.Surjective π → ∀ (D : DegPre R) (P : PolAV (Sp R₁)) (i : D.P.A.left ⟶ P.A.left), IsGrpPullback D.P.A P.A (spMap π) i → LBIso D.P.L (P.L.pull i) → ∃ (D₁ : DegPre R₁) (κ : D.X → (FractionRing R)ˣ) (h : IsPullDeg π D₁ (GlobalTheory.PolDeg.rescale D κ)), h.W = ⊤ ∧ D₁.PsiEven ∧ D₁.TauBimult := by sorry
