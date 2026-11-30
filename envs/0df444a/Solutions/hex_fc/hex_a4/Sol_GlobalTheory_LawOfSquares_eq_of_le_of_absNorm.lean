-- Prove2me | solution 1 for GlobalTheory.LawOfSquares.eq_of_le_of_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:25.007444+00:00
-- url     : https://prove2.me/submissions/f7c1df6d-2bf4-4bfd-b8ed-d612387ec4c5

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_ce.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIndexIdealInfSupLatticesStatement
import Definitions.hex_7e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetSpanConjMulIntegralOfIntegralPairingStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdealStatement
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.LawOfSquares
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity GlobalTheory.BetaEx GlobalTheory.ClassScalarCompare
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
namespace GlobalTheory.LawOfSquares
theorem _root_.solution {I J : Ideal (𝓞 E)} (h : I ≤ J) (h0 : J ≠ ⊥) (e : Ideal.absNorm I = Ideal.absNorm J) :
    I = J := by
  obtain ⟨K, rfl⟩ := Ideal.dvd_iff_le.2 h
  have h1 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [map_mul, mul_eq_left₀ h1, Ideal.absNorm_eq_one_iff] at e
  rw [e, Ideal.mul_top]
end GlobalTheory.LawOfSquares
