-- Prove2me | solution 2 for GlobalTheory.Proof.NarrowJetMoments.clause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:53.56734+00:00
-- url     : https://prove2.me/submissions/c18bbadf-ae86-46c8-bab1-382a758984a3

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Theorems.hex_e5.hex_0b.Thm_GlobalTheory_Proof_NarrowJetMoments_datum_of_off
import Theorems.hex_4e.hex_a9.Thm_GlobalTheory_Proof_NarrowJetMoments_off_of_datum
import Theorems.hex_a6.hex_26.Thm_GlobalTheory_Proof_NarrowJetMoments_concl_iff
import Theorems.hex_55.hex_22.Thm_GlobalTheory_Proof_NarrowJetMoments_conclA_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NarrowJetMoments
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
variable {X : Fields} (A : Amb X) (Pr : Primes X) (u : Pr.Word) {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 X.K))
  (ι : X.K →+* ℂ_[p]) (uu : X.Tau → ℂ_[p]) {a b : ℕ} (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
  {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E a (Pr.vT u) SG) (d' : DecoSet X.E b (Pr.vT u) SG')
namespace GlobalTheory.Proof.NarrowJetMoments
theorem _root_.solution (hS : SB ⊆ Sall) (hT0 : Pr.T u ≠ 0) (hT : ∀ P ∈ SB, (Pr.T u : 𝓞 X.E) ∉ P.asIdeal) (cA cB' : ℕ) :
    ClauseA A Pr u w ι uu SB Sall d d' cA cB' ↔ ClauseB A Pr u w ι uu SB Sall d d' cA cB' := by
  constructor
  · intro h Φ hΦ
    obtain ⟨Ξ, h1, h2⟩ := off_of_datum hT0 hT hΦ
    rw [← concl_iff, ← conclA_congr A Pr u w ι uu Sall d d' cA _ h2]
    exact h Ξ h1
  · intro h Ξ hΞ
    rw [concl_iff]
    exact h Ξ (datum_of_off hS hT0 hT hΞ)
end GlobalTheory.Proof.NarrowJetMoments
