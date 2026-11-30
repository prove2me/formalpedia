-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.eq_uniformizer_mul_of_constantCoeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:53:37.771435+00:00
-- url     : https://prove2.me/submissions/8ddbed8b-5dfe-44be-93da-2608411f3d10

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_e7.hex_e7.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__S_apply_7080aa18b18f
import Theorems.hex_63.hex_ff.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__S_X_d43594fd0c02
import Theorems.hex_8c.hex_d4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_rep
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_be.hex_95.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_cc_subst
import Theorems.hex_88.hex_b3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba
import Theorems.hex_75.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____cc_4ec2a86900b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) {a : LetA O n} (ha : a ∈ W.AΔ)
    (h0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) : ∃ r ∈ W.AΔ, a = W.π₀ * r := by
  have hLR := Formalism.MainNotions.LiftingTheory.lifta_ring_of W hR
  obtain ⟨F, hF⟩ := rep W hR ha
  have hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0 := by
    intro i
    rw [← Formalism.MainNotions.UnusedSlot80.ToolsR.cc_subst (Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_cc hR), ← ιS_apply W hR, ← hF i]
    exact h0 i
  choose F' hF' using fun i => PowerSeries.X_dvd_iff.mpr (hF0 i)
  have he : a = W.π₀ * fun i => ιS W hR (F' i) := by
    funext i
    rw [hF i, hF' i, map_mul, ιS_X]
    rfl
  refine ⟨_, Formalism.MainNotions.LiftingTheory.lifta_divΔ W _ _ hLR.πΔ hLR.πU (he ▸ ha), he⟩
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
