-- Prove2me | solution 1 for GlobalTheory.Doubling.norm_sigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:18:01.133329+00:00
-- url     : https://prove2.me/submissions/404dccbc-470f-441b-a968-cda9ec4012e9

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AlgebraMapNormTensorEqProdConjugates
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
namespace GlobalTheory.Doubling
theorem _root_.solution (σ : E →ₐ[F] E) (x : R ⊗[F] E) :
    Algebra.norm R (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ x) = Algebra.norm R x :=
  Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R := R) (A₁ := R))
    (AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ))) x
end GlobalTheory.Doubling
