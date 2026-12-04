-- Prove2me | Theorems.hex_2e.hex_de.Thm_GlobalTheory_WeylLatDualProof_map_nablaX_expand
-- name    : GlobalTheory.WeylLatDualProof.map_nablaX_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:34.439546+00:00
-- url     : https://prove2.me/theorems/2ede6c03-c7bb-5c10-9e4f-deaec2d30695
-- title:
--   Weyl Lat Dual Proof: map nabla X expand
-- statement:
--   The Weyl Lat Dual Proof construction uses the map nabla X expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDeXExpand.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDeXExpand.lean#L25-L41

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDeXExpand
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof

theorem GlobalTheory.WeylLatDualProof.map_nablaX_expand (p : ℕ) [Fact p.Prime] {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N : ℕ)
    (nu : Lt → YoungDiagram) (hY : ∀ s, (nu s).colLen 0 ≤ N) (ι : Lt → Type) [∀ s, Fintype (ι s)]
    (b : ∀ s, ι s → MvPolynomial (Fin N × Fin N) ℚ) (c : ∀ s, IncreasingRowChoicePerColumn N (nu s) → ι s → ℤ)
    (hb : ∀ s J, GlobalTheory.WeylMinorDual.colProd ℚ N (nu s) (hY s) J = ∑ k, (c s J k : ℚ) • b s k)
    (J : ∀ s, IncreasingRowChoicePerColumn N (nu s)) :
    MvPolynomial.map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J) =
      ∑ κ : (∀ s, ι s), (∏ s, ((c s (J s) (κ s) : ℤ) : ℂ_[p])) •
        MvPolynomial.map (algebraMap ℚ ℂ_[p]) (∏ s, MvPolynomial.rename (sig N s) (b s (κ s))) := by sorry
