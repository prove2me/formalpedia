-- Prove2me | Theorems.hex_06.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_intSpan_subP
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_intSpan_subP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:03:41.10359+00:00
-- url     : https://prove2.me/theorems/0689d8b4-e8cd-5d11-896c-ba3f711ca099
-- title:
--   Local Lattice Bases: bw A int Span sub P
-- statement:
--   The Local Lattice Bases construction uses the bw A int Span sub P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L728-L756
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L728-L756

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
open Classical

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_intSpan_subP (D : D7) (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (τv : D.what₂.Tau)
    (o : D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ) (ho : ∀ τ, τ ≠ τv → o τ = 1) (c : ℂ)
    (hB : ∀ g ∈ delSq ℤ N (lam τv),
      c • Formalism.GradedWeylDivisibility.rowAct ℂ (o τv) (MvPolynomial.map (Int.castRingHom ℂ) g) ∈
        bwA_span (bwA_Ow D w) le_rfl (lam τv).natW)
    (P : MvPolynomial (D.what₂.Tau × Fin N × Fin N) ℂ) (hP : P ∈ Formalism.L2.Forms.IntSpan D w lam) :
    c • subP o P ∈ Formalism.L2.Forms.IntSpan D w lam := by sorry
