-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.iLM_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:43:50.199146+00:00
-- url     : https://prove2.me/submissions/66102ab4-d653-4154-a8b6-56d834a00e0c

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.RepresentationBoundsCohomology.SF
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A]
  (n : Type) [Fintype n] [DecidableEq n] (ρ : A →+* Matrix n n O)
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (a : A) (u : LatM O O n ρ) : iLM O n ρ (a • u) = a • iLM O n ρ u := by
  funext k
  show algebraMap O (FractionRing O) (∑ j, (ρ a) k j • u j) =
    ∑ j, (ρ a) k j • algebraMap O (FractionRing O) (u j)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_eq_mul, map_mul, Algebra.smul_def]
end Formalism.MainNotions.N.KFin
