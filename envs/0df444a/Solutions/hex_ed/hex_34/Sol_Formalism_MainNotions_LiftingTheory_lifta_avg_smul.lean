-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifta_avg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:22.239573+00:00
-- url     : https://prove2.me/submissions/74fb2a78-cd6f-4aae-8f72-abf2a8573806

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_1e.hex_c3.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_apply
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gammaD_semilinear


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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (d : O) (a : LetA O n)
    (ha : a ∈ W.AΔ) (x : W.DD T) : lifta_avg W T d (a • x) = a • lifta_avg W T d x := by
  have h : ∑ δ ∈ W.DelF, W.γD T δ (a • x) = ∑ δ ∈ W.DelF, a • W.γD T δ x :=
    Finset.sum_congr rfl (fun δ hδ => by rw [gammaD_semilinear, ha δ hδ])
  rw [lifta_avg_apply, lifta_avg_apply, h, ← Finset.smul_sum, smul_comm]
end Formalism.MainNotions.LiftingTheory
