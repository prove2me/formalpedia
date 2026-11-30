-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.KU.sgU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:53.260869+00:00
-- url     : https://prove2.me/submissions/349775d9-5cc8-42de-8484-c4a35c7965b6

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_18.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_HolomorphicIntegrality_HolInt
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Definitions.hex_43.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZero
import Definitions.hex_2e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_HolomorphicIntegrality_SgU
import Theorems.hex_a0.hex_e9.Thm_GlobalTheory_K4_TopUnits_siegel_hol
import Theorems.hex_10.hex_89.Thm_GlobalTheory_KZ_siegel_ne_zero
import Theorems.hex_f4.hex_86.Thm_UpperTheory_V_Z_Kato_Sym_KU_hol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym.KU
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (c : ℕ) (x : Fin 2 → ℚ), GlobalTheory.Sieg.admitted c x → IsU X (siegel X c x) := by
  intro Ω _ _ _ ε X c x hx
  have hne := siegel_ne_zero Ω ε X c x hx
  obtain ⟨h1, h2⟩ := TopUnits.siegel_hol X hx
  refine ⟨hne, fun W hW => ?_⟩
  have a1 := (W.valuation_le_one_iff _).mpr (KU.hol Ω ε X _ h1 W hW)
  have a2 := (W.valuation_le_one_iff _).mpr (KU.hol Ω ε X _ h2 W hW)
  have a3 : W.valuation (siegel X c x) * W.valuation (siegel X c x)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  refine le_antisymm a1 ?_
  by_contra hlt
  push_neg at hlt
  have := mul_lt_one_of_lt_of_le hlt a2
  rw [a3] at this
  exact lt_irrefl _ this
end UpperTheory.V.Z.Kato.Sym.KU
