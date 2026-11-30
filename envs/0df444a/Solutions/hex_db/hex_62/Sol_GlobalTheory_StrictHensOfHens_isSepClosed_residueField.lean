-- Prove2me | solution 1 for GlobalTheory.StrictHensOfHens.isSepClosed_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:56.017485+00:00
-- url     : https://prove2.me/submissions/fadd2c84-47d6-41b1-84e0-0806a865913f

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]
namespace GlobalTheory.StrictHensOfHens
theorem _root_.solution : IsSepClosed (ResidueField (SH R Ω)) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed (ResidueField R)
  let e : ResidueField (SH R Ω) ≃+* Ω := resRingEquiv
  refine ⟨fun p hp => ?_⟩
  have h := IsSepClosed.splits_domain (f := e.symm.toRingHom) (p.map e.toRingHom) hp.map
  rwa [Polynomial.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from by
    ext; simp, Polynomial.map_id] at h
end GlobalTheory.StrictHensOfHens
