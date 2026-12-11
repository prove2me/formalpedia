-- Prove2me | Theorems.hex_33.hex_12.Thm_GlobalTheory_CompanFG_dualSet_le_fg
-- name    : GlobalTheory.CompanFG.dualSet_le_fg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:43:40.375568+00:00
-- url     : https://prove2.me/theorems/3312ebe8-e8e9-5a68-b0e8-3097dcb05c47
-- title:
--   Compan FG: dual Set le fg
-- statement:
--   The Compan FG construction uses the dual Set le fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionHermitianLatticeFg.lean#L32-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionHermitianLatticeFg.lean#L32-L67

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsRest
import Definitions.hex_d9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionHermitianLatticeFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanFG

theorem GlobalTheory.CompanFG.dualSet_le_fg {E : Type} [Field E] [NumberField E] {N : ℕ} (σ : E →+* E)
    (J : Matrix (Fin N) (Fin N) E) (hJ : IsUnit J.det) (Lb : Submodule (𝓞 E) (Fin N → E))
    (hsp : Submodule.span E (Lb : Set (Fin N → E)) = ⊤) :
    ∃ M : Submodule (𝓞 E) (Fin N → E), M.FG ∧ dualSet σ J Lb ⊆ M := by sorry
