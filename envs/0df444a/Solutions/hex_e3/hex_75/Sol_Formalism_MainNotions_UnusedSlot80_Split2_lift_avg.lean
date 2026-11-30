-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split2.lift_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:59:57.657516+00:00
-- url     : https://prove2.me/submissions/9a8c4d5a-e483-44a3-b677-1304eb2436d0

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Theorems.hex_b3.hex_00.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2_sum__inv_dea3a71b54bd
import Theorems.hex_a2.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Split2_N_of_Nl
import Theorems.hex_2e.hex_df.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_Nl_8b99356b860a
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split2
theorem _root_.solution (hΔu : IsUnit ((W.DelF.card : ℕ) : O)) {Y : LocLat G Qp LL O}
    (π : LatHom Y.L W.one.L) (c : ZMod n) {z : W.DD Y} (hz : z ∈ W.Nl Y c) {t : W.DD W.one}
    (ht : W.map π z = t) (htΔ : ∀ δ ∈ W.DelF, W.γD W.one δ t = t) :
    ∃ y, Formalism.MainNotions.LiftingTheory.InNΔi W Y c y ∧ W.map π y = t := by
  set s : W.DD Y := ∑ g ∈ W.DelF, W.γD Y g z with hs
  set y : W.DD Y := ((hΔu.unit⁻¹ : Oˣ) : O) • s with hy
  have hsNl : s ∈ W.Nl Y c := Submodule.sum_mem _ fun g _ => γD_Nl W g hz
  have hyNl : y ∈ W.Nl Y c := (W.Nl Y c).smul_of_tower_mem _ hsNl
  have hyΔ : ∀ δ ∈ W.DelF, W.γD Y δ y = y := fun δ hδ => by
    rw [hy, map_smul, sumΔ_inv W Y z δ hδ]
  refine ⟨y, ⟨⟨N_of_Nl W hyNl, hyΔ⟩, hyNl⟩, ?_⟩
  have h1 : ∀ g ∈ W.DelF, W.map π (W.γD Y g z) = t := fun g hg => by rw [W.map_γ, ht, htΔ g hg]
  rw [hy, LinearMap.map_smul_of_tower, hs, map_sum, Finset.sum_congr rfl h1, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul O, smul_smul, hΔu.val_inv_mul, one_smul]
end Formalism.MainNotions.UnusedSlot80.Split2
