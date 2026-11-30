-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:27.090295+00:00
-- url     : https://prove2.me/submissions/76803378-58f4-4c35-bcce-860293cf80b5

import Definitions.hex_73.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatIso
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_H90
import Definitions.hex_f8.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatSmul
import Definitions.hex_35.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LcountNorm
import Definitions.hex_39.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsUnitOneAddGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (L : IsLoc O Δ) (τ₀ : O) : τ₀ - 2 ∈ IsLocalRing.maximalIdeal O ∧ IsUnit (2 + τ₀) ∨ τ₀ + 2 ∈ IsLocalRing.maximalIdeal O ∧ IsUnit (2 - τ₀) ∨
    IsUnit (2 + τ₀) ∧ IsUnit (2 - τ₀) := by
  have h4 : IsUnit (4 : O) := by
    have h := L.two.mul L.two
    norm_num at h
    exact h
  have unit_of : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O → IsUnit (4 + x) := by
    intro x hx
    by_contra hn
    have h1 : 4 + x ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hn
    have h2 : (4 : O) ∈ IsLocalRing.maximalIdeal O := by
      simpa using (IsLocalRing.maximalIdeal O).sub_mem h1 hx
    exact (IsLocalRing.mem_maximalIdeal _).1 h2 h4
  have unit_nm : ∀ x : O, x ∉ IsLocalRing.maximalIdeal O → IsUnit x := by
    intro x hx
    by_contra hn
    exact hx ((IsLocalRing.mem_maximalIdeal _).2 hn)
  by_cases ha : τ₀ - 2 ∈ IsLocalRing.maximalIdeal O
  · left
    refine ⟨ha, ?_⟩
    have h := unit_of _ ha
    convert h using 1
    ring
  · by_cases hb : τ₀ + 2 ∈ IsLocalRing.maximalIdeal O
    · right; left
      refine ⟨hb, ?_⟩
      have h := unit_of _ ((IsLocalRing.maximalIdeal O).neg_mem hb)
      convert h using 1
      ring
    · right; right
      refine ⟨?_, ?_⟩
      · have h := unit_nm _ hb
        convert h using 1
        ring
      · have h := (unit_nm _ ha).neg
        convert h using 1
        ring
end UpperTheory.V.Z.Sym.Loc
