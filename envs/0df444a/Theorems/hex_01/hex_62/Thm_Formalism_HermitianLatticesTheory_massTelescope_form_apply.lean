-- Prove2me | Theorems.hex_01.hex_62.Thm_Formalism_HermitianLatticesTheory_massTelescope_form_apply
-- name    : Formalism.HermitianLatticesTheory.massTelescope_form_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:37:39.309311+00:00
-- url     : https://prove2.me/theorems/0162fc3e-d29a-425e-99fa-f8dcb05e7ece
-- title:
--   Hermitian Lattices Theory: mass Telescope form apply
-- statement:
--   The Hermitian Lattices Theory construction uses the mass Telescope form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/MassTelescope.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/MassTelescope.lean#L33-L34

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem Formalism.HermitianLatticesTheory.massTelescope_form_apply (n : ℕ) (x y : Fin n → K) :
    massTelescope_form K n x y = ∑ i, star (x i) * y i := by sorry
