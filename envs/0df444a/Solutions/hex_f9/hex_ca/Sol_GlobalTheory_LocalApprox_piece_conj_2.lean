-- Prove2me | solution 2 for GlobalTheory.LocalApprox.piece_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:48:19.090505+00:00
-- url     : https://prove2.me/submissions/56022a5f-59a3-42d2-9d09-3c3e80df6ab1

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_57.hex_1d.Thm_GlobalTheory_LocalApprox_mix_map
import Theorems.hex_7a.hex_63.Thm_GlobalTheory_LocalApprox_mix_conj
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.LocalApprox
theorem _root_.solution (S : Subring B) (ψ : A →+* B) {f : A} (hf : f * f = f) (hm : ψ f ∈ S) (β : GL n B) (g : GL n A)
    (y : GL n S) (hy : β * Formalism.UG.bc S.subtype y * β⁻¹ = Formalism.UG.bc ψ g) :
    ∃ y' : GL n S, β * Formalism.UG.bc S.subtype y' * β⁻¹ = Formalism.UG.bc ψ (piece hf g) := by
  have hf' : (⟨ψ f, hm⟩ : S) * ⟨ψ f, hm⟩ = ⟨ψ f, hm⟩ := by
    apply Subtype.ext
    show ψ f * ψ f = ψ f
    rw [← map_mul, hf]
  refine ⟨piece hf' y, ?_⟩
  have hy' : β.val * (y : Matrix n n S).map S.subtype * (β⁻¹).val = (g : Matrix n n A).map ψ :=
    congrArg Units.val hy
  have key : ((piece hf' y : GL n S) : Matrix n n S).map S.subtype =
      ψ f • (y : Matrix n n S).map S.subtype + (1 - ψ f) • (1 : Matrix n n B) := mix_map S.subtype _ _
  have key2 : ((piece hf g : GL n A) : Matrix n n A).map ψ =
      ψ f • (g : Matrix n n A).map ψ + (1 - ψ f) • (1 : Matrix n n B) := mix_map ψ _ _
  apply Units.ext
  show β.val * ((piece hf' y : GL n S) : Matrix n n S).map S.subtype * (β⁻¹).val =
    ((piece hf g : GL n A) : Matrix n n A).map ψ
  rw [key, key2, mix_conj, hy']
end GlobalTheory.LocalApprox
