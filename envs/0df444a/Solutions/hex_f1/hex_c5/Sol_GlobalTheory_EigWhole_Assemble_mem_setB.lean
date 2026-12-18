-- Prove2me | solution 1 for GlobalTheory.EigWhole.Assemble.mem_setB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T06:55:07.059391+00:00
-- url     : https://prove2.me/submissions/e03f9d93-5a3c-420b-87d1-7f073fb8d6f2

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricArithmeticFunctionShiftStatement
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFlagWholeSymbolMultiple
import Definitions.hex_e0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_ea.hex_cb.Thm_GlobalTheory_LatChain_Coh_mul_left
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ConstLat GlobalTheory.ArInt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open GlobalTheory.ShFam.Pad.LieGen
open scoped Classical
open GlobalTheory GlobalTheory.EigWhole GlobalTheory.EigWhole.Assemble
variable {D : D7} (O : Setup D)
namespace GlobalTheory.EigWhole.Assemble
theorem _root_.solution (B : ℝ) {p : ℕ} (hp : p ∈ (NumberField.discr D.host.E).natAbs.primeFactors) : p ∈ Pad.setB O.κ B := by
  have hd : (NumberField.discr D.host.E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero _)
  have hM : O.κ.l.M' ≠ 0 := (Nat.lcm_pos (lt_of_lt_of_le (by norm_num) O.κ.l.three_le) O.κ.l.A_pos).ne'
  exact Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
    ((Nat.dvd_of_mem_primeFactors hp).mul_left 2).mul_right _, mul_ne_zero (mul_ne_zero two_ne_zero hd) hM⟩)
end GlobalTheory.EigWhole.Assemble
