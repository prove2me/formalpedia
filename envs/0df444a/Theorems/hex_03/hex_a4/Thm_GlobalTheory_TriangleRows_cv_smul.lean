-- Prove2me | Theorems.hex_03.hex_a4.Thm_GlobalTheory_TriangleRows_cv_smul
-- name    : GlobalTheory.TriangleRows.cv_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:38:57.054421+00:00
-- url     : https://prove2.me/theorems/03a41f3b-ea98-59b1-9c18-6762d363bb3c
-- title:
--   Triangle Rows: cv smul
-- statement:
--   The Triangle Rows construction uses the cv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleDiagonalDataOfSelfDualNeighbourTriple.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleDiagonalDataOfSelfDualNeighbourTriple.lean#L23-L27

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_ac.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaledStatement
import Definitions.hex_33.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLatticeStatement
import Definitions.hex_c6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDiagonalDataOfSelfDualNeighbourTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.TriangleRows
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {n : ℕ}

theorem GlobalTheory.TriangleRows.cv_smul (a : 𝓞 D.host.E) (x : Fin n → D.host.E) :
    cv D (a • x) = ((sgO D a : 𝓞 D.host.E) : D.host.E) • cv D x := by sorry
