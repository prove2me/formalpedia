-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.deg_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:38.006171+00:00
-- url     : https://prove2.me/submissions/53273aab-5a62-4880-bc54-780227166e8d

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {τ : Type} (mo : MonomialOrder τ) {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S)
    (P : MvPolynomial τ R) (h : mo.leadingCoeff P = 1) :
    mo.degree (map f P) = mo.degree P ∧ mo.leadingCoeff (map f P) = 1 := by
  have hP : MvPolynomial.coeff (mo.degree P) P = 1 := h
  have h1 : MvPolynomial.coeff (mo.degree P) (map f P) = 1 := by
    rw [MvPolynomial.coeff_map, hP, map_one]
  have hd : mo.degree (map f P) = mo.degree P := by
    apply mo.toSyn.injective
    apply le_antisymm
    · rw [MonomialOrder.degree_le_iff]
      intro c hc
      apply MonomialOrder.le_degree
      rw [MvPolynomial.mem_support_iff] at hc ⊢
      rw [MvPolynomial.coeff_map] at hc
      intro h0
      apply hc
      rw [h0, map_zero]
    · apply MonomialOrder.le_degree
      rw [MvPolynomial.mem_support_iff, h1]
      exact one_ne_zero
  refine ⟨hd, ?_⟩
  unfold MonomialOrder.leadingCoeff
  rw [hd, h1]
end Formalism.MainNotions.TestSideCounting
