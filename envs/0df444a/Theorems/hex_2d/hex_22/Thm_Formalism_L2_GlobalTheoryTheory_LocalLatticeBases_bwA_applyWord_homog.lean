-- Prove2me | Theorems.hex_2d.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_applyWord_homog
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_applyWord_homog
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:22:27.594067+00:00
-- url     : https://prove2.me/theorems/2d22f4bd-e4ee-594f-a2f2-d91fbdfdd4d5
-- title:
--   Local Lattice Bases: bw A apply Word homog
-- statement:
--   The Local Lattice Bases construction uses the bw A apply Word homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L407-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L407-L438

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
variable {R : Type} [CommRing R] {r n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_applyWord_homog (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) (w : List (Fin r × Fin r × ℕ)) :
    ∃ μ : Fin r → ℤ, MvPolynomial.IsWeightedHomogeneous (bwA_wZ r n) (Formalism.GradedWeylDivisibility.applyWord R w (Formalism.GradedWeylDivisibility.hw R hn ν)) μ := by sorry
