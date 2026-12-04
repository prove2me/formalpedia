-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKDim.lift_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:29.41498+00:00
-- url     : https://prove2.me/submissions/764bee9f-6466-4421-b0eb-fbe6edd2bfdf

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTmulOneOfFrobFixedOfMemFilZero
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExact
import Theorems.hex_e8.hex_61.Thm_P2M_GlobalTheory_CompanionTheory_BKDim_act__V_sub_mem_0cdaa90202c1
import Theorems.hex_51.hex_0c.Thm_GlobalTheory_DRFil_exists_mem_FilV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution (h5 : LocalSituation.TateFilteredInvariants PD) (hO : GoodO (Qp := Qp) LL O) (A : GRep G Qp LL O)
    (hA : IsDR PD A.ρ) (c : G → A.V) (x : A.V ⊗[Qp] B)
    (hx : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD A.ρ g x - x) :
    ∃ d ∈ DdR PD A.ρ, ιV PD (LL := LL) (V := A.V) x - d ∈ FilV PD (LL := LL) (V := A.V) 0 := by
  obtain ⟨a, ha⟩ := GlobalTheory.DRFil.exists_mem_FilV PD (LL := LL) (ιV PD (LL := LL) (V := A.V) x)
  obtain ⟨w, hw, hw'⟩ := h5 LL O hO A hA a 0 _ ha (act_ιV_sub_mem PD A.ρ c x hx)
  exact ⟨w, hw.1, hw'⟩
end GlobalTheory.CompanionTheory.BKDim
