-- Prove2me | solution 1 for GlobalTheory.SelMatrixCompare.selmer_iff_selmer_matrix_at_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:52:32.163774+00:00
-- url     : https://prove2.me/submissions/8884be13-1f74-423c-b438-a2ffbb190250

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_SelMatrixCompare_isSelMatrix_iff
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_TwSys_SlopeTestRemainingChoices_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
open GlobalTheory GlobalTheory.SelMatrixCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)
namespace GlobalTheory.SelMatrixCompare
theorem _root_.solution : ThmS bkP ↔ SelmerMatrixChosenPrimes bkP := by
  constructor
  · intro h i s hG M hM A ι _ P d Q hA hQ
    obtain ⟨a, Φ, hΦ⟩ := h i s hG M ι P d Q hM hA.empty hQ
    exact ⟨a, Φ, (isSelMatrix_iff bkP i s M d Q a Φ).2 hΦ⟩
  · intro h i s hG M ι _ P d Q hM hA hQ
    obtain ⟨a, Φ, hΦ⟩ := h i s hG M hM ∅ ι P d Q hA hQ
    exact ⟨a, Φ, (isSelMatrix_iff bkP i s M d Q a Φ).1 hΦ⟩
end GlobalTheory.SelMatrixCompare
