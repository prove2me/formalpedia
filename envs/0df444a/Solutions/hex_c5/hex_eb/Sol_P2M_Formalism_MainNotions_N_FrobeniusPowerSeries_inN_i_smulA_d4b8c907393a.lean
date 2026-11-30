-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_inN_i_smulA_d4b8c907393a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:24:21.114111+00:00
-- url     : https://prove2.me/submissions/76549030-3bf8-4bf6-993d-7adb302fb7cd

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Theorems.hex_8c.hex_e4.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) {a : LetA O n} (ha : a ∈ W.AΔ) {x : W.DD T}
    (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T i x) : Formalism.MainNotions.LiftingTheory.InNΔi W T i (a • x) := by
  obtain ⟨hx1, hx2⟩ := (lemGB_inNΔi_iff W).mp hx
  have h1 := (lemGB_memNΔ W).mp hx1
  refine (lemGB_inNΔi_iff W).mpr ⟨(lemGB_memNΔ W).mpr ⟨(W.N T).smul_mem a h1.1, fun δ hδ => ?_⟩,
    (W.Nl T i).smul_mem a hx2⟩
  rw [← algebraMap_smul W.EE a x, W.γD_smul, W.γE_ext, show letγ (W.γ₀ δ) a = a from ha δ hδ, h1.2 δ hδ]
end Formalism.MainNotions.N.FrobeniusPowerSeries
