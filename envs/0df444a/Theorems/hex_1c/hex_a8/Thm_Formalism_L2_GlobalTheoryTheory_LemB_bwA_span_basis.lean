-- Prove2me | Theorems.hex_1c.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_LemB_bwA_span_basis
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.bwA_span_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:45:59.769401+00:00
-- url     : https://prove2.me/theorems/1ca8ba4c-54cd-590a-b494-9a89e56ac28a
-- title:
--   Lem B: bw A span basis
-- statement:
--   The Lem B construction uses the bw A span basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingAdjointness.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingAdjointness.lean#L58-L77

import Definitions.hex_c0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingEqLimitPairing
import Definitions.hex_ea.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingAdjointness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.LemB.bwA_span_basis (O : Subring ℂ) {N : ℕ} (ν : Fin N → ℕ) {κ : Type} [Fintype κ]
    (b : Module.Basis κ ℤ (Formalism.GradedWeylDivisibility.weyl ℤ N N le_rfl ν)) :
    bwA_span (K := ℂ) O le_rfl ν = Submodule.span O (Set.range fun k => MvPolynomial.map (Int.castRingHom ℂ)
      ((b k : Formalism.GradedWeylDivisibility.weyl ℤ N N le_rfl ν) : MvPolynomial (Fin N × Fin N) ℤ)) := by sorry
