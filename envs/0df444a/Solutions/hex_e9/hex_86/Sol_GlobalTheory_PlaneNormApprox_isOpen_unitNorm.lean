-- Prove2me | solution 1 for GlobalTheory.PlaneNormApprox.isOpen_unitNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:54:42.707849+00:00
-- url     : https://prove2.me/submissions/bd0c8b45-971c-40b2-a55b-260eab3c817a

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
import Theorems.hex_20.hex_63.Thm_GlobalTheory_PlaneNormApprox_isUnitNorm_nhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F] [NumberField E] (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
variable [IsModuleTopology K (K ⊗[F] E)] [IsTopologicalRing (K ⊗[F] E)]
namespace GlobalTheory.PlaneNormApprox
theorem _root_.solution {X : Type} [TopologicalSpace X] {σ : E →ₐ[F] E} (h : IsCMExt F E σ)
    {f : X → K ⊗[F] E} (hf : Continuous f) (hfix : ∀ t, sigR K σ (f t) = f t) :
    IsOpen {t | IsUnitNorm K σ (f t)} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  filter_upwards [hf.continuousAt.eventually (isUnitNorm_nhds K h ht (hfix t))] with s hs using hs (hfix s)
end GlobalTheory.PlaneNormApprox
