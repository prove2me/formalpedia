-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.sig_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:11:59.679132+00:00
-- url     : https://prove2.me/submissions/55626e83-ac9d-41b8-9de2-d445375fd66a

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible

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
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution {n : ℕ} (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (l : ℕ) :
    Formalism.NOK.sigNOK l (2 * A.G₀) (A.M l) A.j ≤ A.σ l := by
  unfold Formalism.NOK.sigNOK Formalism.MainNotions.ArcLiftingSetup.ArcP.σ
  set x : ℝ := (((2 * A.G₀ : ℕ) : ℝ) + (A.M l : ℝ) / (l : ℝ) ^ (A.j - 1)) * l / ((l : ℝ) - 1) ^ 2
  have hx : 0 ≤ x := by positivity
  have h1 := Nat.floor_le hx
  have h2 := Nat.le_ceil (x + 1)
  have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (⌈x + 1⌉₊ : ℝ) := by push_cast; linarith
  exact_mod_cast this
end Formalism.MainNotions.UnusedSlot80.Relay2
