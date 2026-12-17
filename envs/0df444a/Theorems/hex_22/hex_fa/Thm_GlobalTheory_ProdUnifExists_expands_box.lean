-- Prove2me | Theorems.hex_22.hex_fa.Thm_GlobalTheory_ProdUnifExists_expands_box
-- name    : GlobalTheory.ProdUnifExists.expands_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:24:06.194328+00:00
-- url     : https://prove2.me/theorems/22fa74c7-03b3-59cc-a544-62409996f2a6
-- title:
--   Prod Unif Exists: expands box
-- statement:
--   The Prod Unif Exists construction uses the expands box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationProductOfUniformisedGroups.lean#L252-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationProductOfUniformisedGroups.lean#L252-L298

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrBoxOfIsSumDeg
import Definitions.hex_5e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExternalTensorRigidifiedCubicalProductStatement
import Definitions.hex_d0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibreProductSumPolarisedAbelianVariStatement
import Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionProductOverThickeningOfSumDataStatement
import Definitions.hex_36.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TMulOfBox
import Definitions.hex_16.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdUnit
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmCharHom
import Definitions.hex_cc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingBoxProductOfRestrictedIsosStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigAlongBox
import Definitions.hex_cb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastLast
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatBox
import Definitions.hex_40.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
import Definitions.hex_0a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegenerationStatement
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyLinearIndependentProductDegenerationStatement
import Definitions.hex_af.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionModIdealPowBoxProductEqBoxProductStatement
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDimTensor
import Definitions.hex_09.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamDimOfExpBij
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpBijOfBasisCard
import Definitions.hex_5f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationProductOfUniformisedGroups
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnifExists
open GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ D : DegData R I}
  {A₁ A₂ A : PolAV (Sp (FractionRing R))} {G₁ G₂ : Over (Sp R)}
  [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]
  {p₁ : D.toPre.P.A ⟶ D₁.toPre.P.A} {p₂ : D.toPre.P.A ⟶ D₂.toPre.P.A} {q₁ : D.toPre.X →+ D₁.toPre.X}
  {q₂ : D.toPre.X →+ D₂.toPre.X} {a₁ : A.A ⟶ A₁.A} {a₂ : A.A ⟶ A₂.A}
set_option maxHeartbeats 1600000

theorem GlobalTheory.ProdUnifExists.expands_box (hD : IsSumDeg D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂)
    {U₁ : UnifPre I D₁ A₁ G₁} {U₂ : UnifPre I D₂ A₂ G₂} {U : UnifPre I D A (G₁ ⊗ G₂)}
    {wM : LB.Iso D.toPre.P.L (extLB D₁.toPre.P.L D₂.toPre.P.L p₁.left p₂.left)} (hwM : wM.IsGen)
    {wL : LB.Iso U.LG.L (extLB U₁.LG.L U₂.LG.L (fst G₁ G₂).left (snd G₁ G₂).left)} (hwL : wL.IsGen)
    (hU : IsProdUnif U₁ U₂ U p₁ p₂ q₁ q₂ a₁ a₂)
    (ht : ∀ e x, IsBoxGen (Y := (thickObj R I e (G₁ ⊗ G₂)).left) (Y₁ := (thickObj R I e G₁).left)
        (Y₂ := (thickObj R I e G₂).left) wM ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left ((U.gt e).t x) ((U₁.gt e).t (q₁ x)) ((U₂.gt e).t (q₂ x)))
    (Q : ∀ e, BoxSq (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
        (T₂ := (thickObj R I e G₂).left) wM wL (U.w e) (U₁.w e) (U₂.w e) ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left) {k : ℕ} {s : U.SecK k} {s₁ : U₁.SecK k} {s₂ : U₂.SecK k}
    (hs : IsBoxSec (Y := pullback (G₁ ⊗ G₂).hom (jK R)) (Y₁ := pullback G₁.hom (jK R)) (Y₂ := pullback G₂.hom (jK R))
      wL ((Over.pullback (jK R)).map (fst G₁ G₂)).left ((Over.pullback (jK R)).map (snd G₁ G₂)).left s s₁ s₂)
    {E : Fam D.toPre (FractionRing R) k} {E₁ : Fam D₁.toPre (FractionRing R) k} {E₂ : Fam D₂.toPre (FractionRing R) k}
    (hE : IsBoxFam₂ p₁ p₂ q₁ q₂ wM (FractionRing R) k E E₁ E₂) (H₁ : U₁.Expands k s₁ E₁) (H₂ : U₂.Expands k s₂ E₂) :
    U.Expands k s E := by sorry
