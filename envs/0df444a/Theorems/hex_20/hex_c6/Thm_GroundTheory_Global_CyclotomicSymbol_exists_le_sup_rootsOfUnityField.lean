-- Prove2me | Theorems.hex_20.hex_c6.Thm_GroundTheory_Global_CyclotomicSymbol_exists_le_sup_rootsOfUnityField
-- name    : GroundTheory.Global.CyclotomicSymbol.exists_le_sup_rootsOfUnityField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:56.473294+00:00
-- url     : https://prove2.me/theorems/20c61987-6f0a-595e-979c-61cb0fc46419
-- title:
--   Cyclotomic Symbol: exists le sup roots Of Unity Field
-- statement:
--   The Cyclotomic Symbol construction uses the exists le sup roots Of Unity Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Cyclotomic.lean#L16-L36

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

theorem GroundTheory.Global.CyclotomicSymbol.exists_le_sup_rootsOfUnityField (K L : FiniteSubfield) (hL : L.1 ≤ K.1 ⊔ maxCyclotomic) :
    ∃ m : ℕ+, L.1 ≤ K.1 ⊔ rootsOfUnityField m := by sorry
