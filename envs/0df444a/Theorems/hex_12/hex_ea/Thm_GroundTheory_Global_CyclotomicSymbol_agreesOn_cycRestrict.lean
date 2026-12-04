-- Prove2me | Theorems.hex_12.hex_ea.Thm_GroundTheory_Global_CyclotomicSymbol_agreesOn_cycRestrict
-- name    : GroundTheory.Global.CyclotomicSymbol.agreesOn_cycRestrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:48.274496+00:00
-- url     : https://prove2.me/theorems/12eaf895-962e-5487-8c20-942ab191ca2c
-- title:
--   Cyclotomic Symbol: agrees On cyc Restrict
-- statement:
--   The Cyclotomic Symbol construction uses the agrees On cyc Restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L38-L39

import Mathlib
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic

theorem GroundTheory.Global.CyclotomicSymbol.agreesOn_cycRestrict (m : ℕ+) (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) : AgreesOn m g (cycRestrict g) := by sorry
