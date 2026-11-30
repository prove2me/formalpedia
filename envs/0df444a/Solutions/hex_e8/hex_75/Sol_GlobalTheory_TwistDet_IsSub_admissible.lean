-- Prove2me | solution 1 for GlobalTheory.TwistDet.IsSub.admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:08:03.710237+00:00
-- url     : https://prove2.me/submissions/436da8ea-056d-4e9f-ba2b-1f869807b033

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Theorems.hex_86.hex_11.Thm_GlobalTheory_TwistDet_exists_splitK
import Theorems.hex_75.hex_0c.Thm_GlobalTheory_TwistDet_goodChar_of_over
import Theorems.hex_b4.hex_1b.Thm_GlobalTheory_TwistDet_IsSub_conjCl
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.TwistDet
namespace IsSub
theorem _root_.solution {ι : Type} {i : X.Tw} {M : ℕ} {A : Finset (PlE D.host)} {P : ι → PlE D.host}
    {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))} (hd : IsCoord Y i M d)
    (hA : SlopeTestRemainingChoices X i M A P fun q => d (P q)) (hq : placesOver D.host.E D.host.q ⊆ A)
    (hd' : placesOver D.host.E D.host.d ⊆ A) {J : Finset ι} {Q : Finset (PlE D.host)} (h : IsSub P J Q) :
    QOk X i Q ∧ Formalism.MainNotions.IntegralHeckeForms.ClsQ (D := D) Q ∧ Disjoint Q A ∧
      ∀ v ∈ Q, GoodChar X i M v (d v) ∧ normV v % (2 * X.l i ^ M) = 1 := by
  have h1 := fun v hv => ((h v).1 hv).elim fun q hq => hA.1 q v hq.2
  refine ⟨⟨fun v hv => (h1 v hv).1, Finset.disjoint_left.2 fun v hv => (h1 v hv).2.2.2.1, h.conjCl⟩, fun v hv => ?_,
    Finset.disjoint_left.2 fun v hv => (h1 v hv).2.2.2.2.1, fun v hv => ⟨?_, (h1 v hv).2.2.2.2.2⟩⟩
  · refine exists_splitK (h1 v hv).2.1 (h1 v hv).2.2.1 ?_ (fun e => (h1 v hv).2.2.2.2.1 (hq e)) fun e => (h1 v hv).2.2.2.2.1 (hd' e)
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd _ (Dvd.intro (X.l i ^ M) rfl), (h1 v hv).2.2.2.2.2]
  · obtain ⟨q, hq, ho⟩ := (h v).1 hv
    rcases ho with rfl | hc
    · exact hA.2.2 q
    · have hP : P q ∈ Q := (h _).2 ⟨q, hq, over_refl _⟩
      obtain ⟨s, hs⟩ := Y.delU_conj i Q M (P q) hP v hv hc
      refine goodChar_of_over (Or.inr hc) (hA.2.2 q) s fun σ => ?_
      rw [← hd Q h.conjCl v hv, ← hd Q h.conjCl _ hP, hs]
end IsSub
end GlobalTheory.TwistDet
