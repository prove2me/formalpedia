-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top.isEmbedding_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:40.241431+00:00
-- url     : https://prove2.me/submissions/a3b60ad6-c337-4d74-ace0-e02ebec0d9ed

import Mathlib
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Theorems.hex_46.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_isEmbedding_affCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top
open MvPolynomial ReciprocityTheory.AnForm.R
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MvPolynomial (Σ k, ι k) ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top
theorem _root_.solution (p : (k : K) → ι k) :
    Topology.IsEmbedding (fun x : src P p => coord P p x) := by
  have h : Topology.IsEmbedding
      (fun y : (Σ k, ι k) → ℂ => (renPt y : Fin (Fintype.card (Σ k, ι k)) → ℂ)) :=
    Function.LeftInverse.isEmbedding (f := fun t => t ∘ Fintype.equivFin (Σ k, ι k))
      (fun y => by funext q; simp [renPt]) (by fun_prop) (by fun_prop)
  exact h.comp (isEmbedding_affCoord p)
end GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top
