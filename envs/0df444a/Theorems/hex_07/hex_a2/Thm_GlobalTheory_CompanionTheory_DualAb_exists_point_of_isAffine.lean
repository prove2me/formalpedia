-- Prove2me | Theorems.hex_07.hex_a2.Thm_GlobalTheory_CompanionTheory_DualAb_exists_point_of_isAffine
-- name    : GlobalTheory.CompanionTheory.DualAb.exists_point_of_isAffine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:08:18.988641+00:00
-- url     : https://prove2.me/theorems/07a2fde8-7a4e-56f8-b89f-1ff8c0163ee6
-- title:
--   Dual Ab: exists point of is Affine
-- statement:
--   The Dual Ab construction uses the exists point of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPointOfIsAffine.lean#L223-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPointOfIsAffine.lean#L223-L239

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundleIsoDescendsToSubringOfFinset
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeTwoProjectiveFactors
import Definitions.hex_5f.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPointOfIsAffine
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualAb
variable {R : Type} [CommRing R] [IsNoetherianRing R] {A B : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.CompanionTheory.DualAb.exists_point_of_isAffine (hA : IsAbelianScheme A) {P : LB (A ⊗ B).left} (hP : P.IsLB)
    (U : UnivNoeth A B P) {T : Over (Sp R)} [IsAffine T.left] {M : LB (A ⊗ T).left} (hM : M.IsLB)
    (hadd : IsAdditive M) : ∃ x : T ⟶ B, cls M hM = evc hP (fst A T) (snd A T ≫ x) := by sorry
