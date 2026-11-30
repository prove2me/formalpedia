-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.PhiBasis_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:05:56.935179+00:00
-- url     : https://prove2.me/submissions/17238cfc-ff4a-4153-88a9-3aceb7ef3551

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_a5.hex_a9.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_main
import Theorems.hex_b6.hex_36.Thm_Formalism_MainNotions_LiftingTheory_phib_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
theorem _root_.solution (W : LocWach PD LL O v n)
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] : PhiBasis W := by
  intro a
  have hφ : W.φ₀ PowerSeries.X = (1 + PowerSeries.X) ^ PD.p - 1 := by rw [W.φ₀_X, W.q₀_def]
  choose e he using fun i : ZMod n => phib_main PD.p PD.hp W.φ₀ hφ (a i)
  refine ⟨fun k j => e (j + 1) k, ?_⟩
  funext i
  rw [Finset.sum_apply, he i]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = PowerSeries.X ^ (k : ℕ) * W.φ₀ (e (i - 1 + 1) k)
  rw [sub_add_cancel]
end Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
