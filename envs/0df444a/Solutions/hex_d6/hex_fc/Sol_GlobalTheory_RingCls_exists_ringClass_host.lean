-- Prove2me | solution 1 for GlobalTheory.RingCls.exists_ringClass_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:52.025416+00:00
-- url     : https://prove2.me/submissions/e5c2a229-bc43-41aa-aa27-7bf525a342a8

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_63.hex_a5.Thm_GlobalTheory_RingCls_ringClass_laws
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
namespace GlobalTheory.RingCls
theorem _root_.solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) (R : Ranks) (H : Host R) (what₂ : Rows.Data R)
    (N : NData R H what₂) (cc : N.Om ≃+* N.Om) (Tw : Type) (l : Tw → ℕ) [lPrime : ∀ i, Fact (l i).Prime] :
    ∃ (C : Tw → Finset (HeightOneSpectrum (𝓞 H.E)) → Type) (_ : ∀ i Q, CommGroup (C i Q))
      (_ : ∀ i Q, Fintype (C i Q)) (art : ∀ i Q, G H.E N.Om →* C i Q)
      (res : ∀ i (Q Q' : Finset (HeightOneSpectrum (𝓞 H.E))), Q' ⊆ Q → (C i Q →* C i Q')),
      (∀ i Q (x : C i Q), ∃ n : ℕ, x ^ (l i ^ n) = 1) ∧
      (∀ i Q, Function.Surjective (art i Q)) ∧
      (∀ i Q, IsOpen ((art i Q).ker : Set (G H.E N.Om))) ∧
      (∀ i Q, AntiHom cc (art i Q)) ∧
      (∀ i Q v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, art i Q σ = 1) ∧
      (∀ i Q, (∀ v ∈ Q, v ∉ placesOver H.E (l i)) → ∀ (A' : Type) [CommGroup A'] [Finite A'],
        (∀ x : A', ∃ n : ℕ, x ^ (l i ^ n) = 1) → ∀ φ : G H.E N.Om →* A',
        IsOpen (φ.ker : Set (G H.E N.Om)) → AntiHom cc φ →
        (∀ v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, φ σ = 1) →
        ∃ f : C i Q →* A', f.comp (art i Q) = φ) ∧
      ∀ i Q Q' (h : Q' ⊆ Q), (res i Q Q' h).comp (art i Q) = art i Q' := by
  have : IsCMField H.E := H.isCMField_hostE
  have h := fun i => ringClass_laws hA H.E N.Om cc (l i) (lPrime i).out
  exact ⟨fun i Q => RingClass cc (l i) Q, inferInstance, fun i Q => @Fintype.ofFinite _ ((h i).1 Q),
    fun i Q => art cc (l i) Q, fun i => res cc (l i), fun i => (h i).2.1, fun i => (h i).2.2.1,
    fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2.1, fun i => (h i).2.2.2.2.2.1,
    fun i => (h i).2.2.2.2.2.2.1, fun i => (h i).2.2.2.2.2.2.2⟩
end GlobalTheory.RingCls
