-- Prove2me | solution 1 for GlobalTheory.AlgWtF.DDHwT.wOf_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:58:08.055+00:00
-- url     : https://prove2.me/submissions/2d9121c2-492e-4fb5-b2d0-be74dce56566

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Definitions.hex_bf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZerStatement
import Definitions.hex_85.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRationalPointMatrixHomSurjectiveOnto
import Definitions.hex_5b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HighestWeightDoubleDualUpperTriangularEigenvecto
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHwT
open Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]
namespace GlobalTheory.AlgWtF.DDHwT
theorem _root_.solution (lam : ι → DomWeight n) (u : VVIdx lam → K) (hu : u ≠ 0) : wOf lam u ≠ 0 := by
  intro h0
  apply hu
  funext j
  exact Fintype.linearIndependent_iff.mp (bVVfun_spec K lam).1 u h0 j
end GlobalTheory.AlgWtF.DDHwT
