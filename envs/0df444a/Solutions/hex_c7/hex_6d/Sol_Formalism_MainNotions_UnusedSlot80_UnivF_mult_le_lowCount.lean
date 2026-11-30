-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.mult_le_lowCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:28.9542+00:00
-- url     : https://prove2.me/submissions/d4fc0c0e-d5c6-4fd8-baea-7f577cb52cc2

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_d9.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_sum_mult_nonneg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution [Fintype (K →ₐ[Qp] LL)] (hDR : Formalism.MainNotions.TruncatedSeriesCountingBounds.DdREqDcris PD LL)
    (hb : Function.Bijective (algebraMap K₀ K)) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ)
    (i : ZMod n) (η : ℕ) :
    ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD T.ρ (Formalism.MainNotions.UnusedSlot80.UnivC.τOver W hb i) a ≤
      Formalism.MainNotions.TruncatedSeriesCountingBounds.lowCount W T i η := by
  unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.lowCount
  refine Finset.single_le_sum (f := fun τ => ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD T.ρ τ a)
    (fun τ _ => ?_) ?_
  · have := ((hDR hb T.V T.ρ T.cont hT).2 τ).1
    exact sum_mult_nonneg PD T.ρ τ η
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Formalism.MainNotions.UnusedSlot80.UnivC.τOver_over W hb i⟩
end Formalism.MainNotions.UnusedSlot80.UnivF
