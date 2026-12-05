-- Prove2me | solution 1 for GlobalTheory.NL.InvBasis.sum_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:40:40.414991+00:00
-- url     : https://prove2.me/submissions/90badcbc-259a-41c1-bd6b-2862f925f81e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_43.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeDeltaInvariantBasis
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_NL_InvBasis_mem_DelF_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.InvBasis
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
theorem solution (x : W.DD T) (δ : W.Gam) (hδ : δ ∈ W.DelF) :
    W.γD T δ (∑ d ∈ W.DelF, W.γD T d x) = ∑ d ∈ W.DelF, W.γD T d x := by
  rw [map_sum]
  rw [mem_DelF_iff] at hδ
  refine Finset.sum_bij' (fun d _ => δ * d) (fun d _ => δ⁻¹ * d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_DelF_iff] at hd ⊢
    exact hδ.mul hd
  · intro d hd
    rw [mem_DelF_iff] at hd ⊢
    exact hδ.inv.mul hd
  · intro d _
    simp
  · intro d _
    simp
  · intro d _
    rw [W.γD_mul]
