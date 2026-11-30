-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MQ.avg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:04:24.606128+00:00
-- url     : https://prove2.me/submissions/1fe85bb6-8c0e-4673-ba88-d860d5186ffe

import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_5b.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfB
import Theorems.hex_55.hex_36.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_delF_mul__122d3c2ae7b6
import Theorems.hex_24.hex_07.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_delF_inv__6fb86d77be88
import Theorems.hex_05.hex_40.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ__A_mul__9dcc0f8c57b3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.MQ
theorem _root_.solution (u : Oˣ) (x : LetA O n) : avg W u x ∈ W.AΔ := by
  show ∀ δ ∈ W.DelF, W.γA δ (avg W u x) = avg W u x
  intro δ' hδ'
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun δ => δ' * δ) (fun δ => δ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact delF_mul' W hδ' ha
  · intro a ha
    exact delF_mul' W (delF_inv' W hδ') ha
  · intro a _
    exact inv_mul_cancel_left δ' a
  · intro a _
    exact mul_inv_cancel_left δ' a
  · intro a _
    exact (γA_mul' W δ' a x).symm
end Formalism.MainNotions.N.Ln34.MQ
