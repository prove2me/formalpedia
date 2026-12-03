-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.tensM_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:42:55.569042+00:00
-- url     : https://prove2.me/submissions/9948b003-fe25-47bb-a7fa-4ecc81736b3c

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
theorem _root_.solution (u : LatM O O n ρ) (x : FractionRing O) :
    tensM O n ρ u (Submodule.Quotient.mk x) = qVM O n ρ (x • iLM O n ρ u) := by
  funext a
  show u a • (Submodule.Quotient.mk x : KO O) =
    (1 : Submodule O (FractionRing O)).mkQ (x • algebraMap O (FractionRing O) (u a))
  rw [← Submodule.Quotient.mk_smul, Submodule.mkQ_apply]
  congr 1
  rw [Algebra.smul_def, smul_eq_mul, mul_comm]
end Formalism.MainNotions.N.KFin
