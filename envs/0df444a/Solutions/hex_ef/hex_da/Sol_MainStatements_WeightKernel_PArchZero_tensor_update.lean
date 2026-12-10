-- Prove2me | solution 1 for MainStatements.WeightKernel.PArchZero.tensor_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:18:40.130013+00:00
-- url     : https://prove2.me/submissions/5ace1aac-5a18-41b0-bfc8-1d165c9e1d8e

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_67.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicTermsVanish
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_0b.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchZero
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PArchZero
variable {D : D7} {V : HSp D}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
open Classical
namespace MainStatements.WeightKernel.PArchZero
theorem _root_.solution (fa : ∀ w, GArch σ J w → ℂ) (ff : ∀ v, GLoc σ J v → ℂ) (w : InfinitePlace F)
    (φ : GArch σ J w → ℂ) :
    tensor σ J (Function.update fa w φ) ff = fun g => rest fa ff w g * φ (projArch σ J w g) := by
  funext g
  rw [tensor, rest, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), Function.update_self,
    Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]]
  ring
end MainStatements.WeightKernel.PArchZero
