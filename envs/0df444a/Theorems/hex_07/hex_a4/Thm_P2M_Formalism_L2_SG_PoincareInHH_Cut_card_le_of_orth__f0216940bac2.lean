-- Prove2me | Theorems.hex_07.hex_a4.Thm_P2M_Formalism_L2_SG_PoincareInHH_Cut_card_le_of_orth__f0216940bac2
-- name    : P2M_Formalism_L2_SG_PoincareInHH_Cut_card_le_of_orth__f0216940bac2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:28:37.755694+00:00
-- url     : https://prove2.me/theorems/07a436eb-8e27-507e-a891-0fe0f8300188
-- title:
--   P2 M Formalism L2 SG Poincare In HH Cut card le of orth  f0216940bac2: P2 M Formalism L2 SG Poincare In HH Cut card le of orth  f0216940bac2
-- statement:
--   The P2 M Formalism L2 SG Poincare In HH Cut card le of orth  f0216940bac2 construction uses the P2 M Formalism L2 SG Poincare In HH Cut card le of orth  f0216940bac2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L124-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L124-L153

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {n : ℕ}

theorem P2M_Formalism_L2_SG_PoincareInHH_Cut_card_le_of_orth__f0216940bac2 (ε : Fin n → Bool) (q : ℕ) (nv : Fin q → Fin n → ℂ) (ξ : Fin n → ℂ)
    (horth : ∀ j k, j ≠ k → hJ ε (nv j) (nv k) = 0) (hneg : ∀ j, (hJ ε (nv j) (nv j)).re < 0)
    (hξ : ∀ j, hJ ε (nv j) ξ = 0) (hξξ : (hJ ε ξ ξ).re ≤ 0) (hne : ξ ≠ 0) :
    q + 1 ≤ (univ.filter fun i => ε i = false).card := by sorry

alias «Formalism».«L2».«SG».«PoincareInHH».«Cut».«card_le_of_orth'» := P2M_Formalism_L2_SG_PoincareInHH_Cut_card_le_of_orth__f0216940bac2
