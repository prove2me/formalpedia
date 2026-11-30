-- Prove2me | Theorems.hex_28.hex_8b.Thm_GlobalTheory_SmGL_PrinProd_char_split
-- name    : GlobalTheory.SmGL.PrinProd.char_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:51.407906+00:00
-- url     : https://prove2.me/theorems/288bae27-4f04-53b0-a14e-638bfa29e8f8
-- title:
--   Prin Prod: char split
-- statement:
--   The Prin Prod construction uses the char split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean#L106-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean#L106-L134

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}

theorem GlobalTheory.SmGL.PrinProd.char_split (ψ₁ : Fin r → kˣ →* ℂˣ) (ψ₂ : Fin t → kˣ →* ℂˣ) (x : Fin (r + t) → kˣ) :
    (∏ i : Fin (r + t), absPow k ((((r + t : ℕ) : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) / 2) (x i)) *
        ∏ i, Fin.append ψ₁ ψ₂ i (x i) =
      ((∏ j : Fin t, absPow k (((t : ℂ) - 1 - 2 * ((j : ℕ) : ℂ)) / 2) (x (Fin.natAdd r j))) *
          ∏ j, ψ₂ j (x (Fin.natAdd r j))) *
        (absPow k ((t : ℂ) / 2) (∏ i : Fin r, x (Fin.castAdd t i)) *
          absPow k (-(r : ℂ) / 2) (∏ j : Fin t, x (Fin.natAdd r j))) *
        ((∏ i : Fin r, absPow k (((r : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) / 2) (x (Fin.castAdd t i))) *
          ∏ i, ψ₁ i (x (Fin.castAdd t i))) := by sorry
