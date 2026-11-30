-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.desc_LiftF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:45:28.218808+00:00
-- url     : https://prove2.me/submissions/26dcd217-06a5-44f9-a2c0-0ea9d9de5ce6

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_53.hex_49.Thm_Formalism_MainNotions_LiftingTheory_desc_LiftF_iff
import Theorems.hex_fc.hex_47.Thm_Formalism_MainNotions_LiftingTheory_desc_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR]
    [IsScalarTower Qp K' BdR] [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (PD : PeriodData G Qp K₀ K B BdR) (PD' : PeriodData G' Qp K₀' K' B BdR)
    (ι : G →* G') (hι : Continuous ι) (g : ℕ) (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
    (hp : PD.p = ℓ) (hp' : PD'.p = ℓ) (hg : 0 < g) (hcor : coreCor PD PD' LL O ι hι g)
    {T₁ T₂ : LocLat G' Qp LL O} (F : LatHom T₁.L T₂.L) (E : ℕ)
    (hE : (resHom ι hι F).LiftF PD E) : F.LiftF PD' (E + padicValNat ℓ g) := by
  obtain ⟨hres, cor, hcr, hcf, hnat⟩ := hcor
  rw [desc_LiftF_iff] at hE ⊢
  rw [hp] at hE
  rw [hp']
  exact desc_sub ℓ O (LatticeCohomology (resLoc ι hι T₁).L) (LatticeCohomology (resLoc ι hι T₂).L) (LatticeCohomology T₁.L) (LatticeCohomology T₂.L)
    (latticeFiniteCohomology PD (resLoc ι hι T₁).L) (latticeFiniteCohomology PD (resLoc ι hι T₂).L) (latticeFiniteCohomology PD' T₁.L) (latticeFiniteCohomology PD' T₂.L)
    (resHom ι hι F).H1map F.H1map (resH1 ι hι T₂) (cor T₁) (cor T₂) g E hg
    (hcr T₂) (fun x => (hnat T₁ T₂ F x).symm) (hres T₂) (hcf T₁) hE
end Formalism.MainNotions.LiftingTheory
