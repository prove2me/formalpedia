-- Prove2me | Theorems.hex_3f.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowDeg_le
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowDeg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:54.906295+00:00
-- url     : https://prove2.me/theorems/3f225327-cd80-55f0-9a45-859d7ad6868c
-- title:
--   Local Lattice Bases: bw A row Deg le
-- statement:
--   The Local Lattice Bases construction uses the bw A row Deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L442-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L442-L477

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowDeg_le {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν)
    (f : MvPolynomial (Fin r × Fin n) ℤ) (hf : f ∈ Formalism.GradedWeylDivisibility.dualWeyl ℤ r n ν)
    (m : Fin r × Fin n →₀ ℕ) (hm : m ∈ f.support) (a : Fin r) :
    Formalism.GradedWeylDivisibility.rowDeg m a ≤ Formalism.GradedWeylDivisibility.rowNu (r := r) ν ⟨0, by have := a.2; omega⟩ := by sorry
