-- Prove2me | solution 1 for GlobalTheory.Mem.R3.MetBase.majAt_self_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:03:46.73248+00:00
-- url     : https://prove2.me/submissions/7bbf3b5c-1fd0-49cc-b7f1-29e96867bdbc

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_fd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVecOfNe
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PtFieldMain
import Definitions.hex_a6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajAtSmulRightOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.MetBase
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.R3.MetBase
theorem _root_.solution (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) (x : V) :
    majAt b X v x x = (((normAt b X v x) ^ 2 : ℝ) : ℂ) := by
  unfold normAt cnorm majAt
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  ring
end GlobalTheory.Mem.R3.MetBase
