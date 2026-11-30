-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.K8.combine_cop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:09.138839+00:00
-- url     : https://prove2.me/submissions/bb0f1a7d-cd46-4660-9eee-65a632416670

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Definitions.hex_50.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CombineProd
import Theorems.hex_f6.hex_f3.Thm_Formalism_MainNotions_WachCoordinates_Br_frobenius_uniformizer_identity
import Theorems.hex_47.hex_a6.Thm_LevelStatements_Lv_psCoprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.K8
theorem _root_.solution [IsDomain O] (hR : Ring9 W) (s s' : ℕ) (hss : s ≠ s') :
    PowerSeries.C (((PD.p : ℕ) : O)) ∈
      Ideal.span ({(baseIdOf hR).Bs.p s, (baseIdOf hR).Bs.p s'} : Set (PowerSeries O)) := by
  obtain ⟨u, hu⟩ := frobenius_uniformizer_identity hR
  have h2 := PD.hp.two_le
  have hℓ : (baseIdOf hR).Bs.ℓ = PD.p := rfl
  have hdvd : (PowerSeries.X * (PowerSeries.X + PowerSeries.C (((baseIdOf hR).Bs.ℓ : ℕ) : O)) :
      PowerSeries O) ∣ (baseIdOf hR).Bs.φ PowerSeries.X := by
    refine ⟨(u : PowerSeries O) * (baseIdOf hR).Bs.q ^ ((baseIdOf hR).Bs.ℓ - 2), ?_⟩
    rw [hu]
    have e : (baseIdOf hR).Bs.ℓ - 1 = ((baseIdOf hR).Bs.ℓ - 2) + 1 := by rw [hℓ]; omega
    rw [e, pow_succ]
    change _ = PowerSeries.X * (baseIdOf hR).Bs.q * _
    ring
  exact (LevelStatements.Lv.psCoprime O (baseIdOf hR).Bs.ℓ (baseIdOf hR).Bs.φ hdvd).2 s s' hss
end Formalism.MainNotions.N.Ln03.K8
