-- Prove2me | Theorems.hex_04.hex_35.Thm_GlobalTheory_FunObj_mem_congLev_of_cong
-- name    : GlobalTheory.FunObj.mem_congLev_of_cong
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:48.080142+00:00
-- url     : https://prove2.me/theorems/0435f95e-e9de-5235-aee3-c3f62a6b6cff
-- title:
--   Fun Obj: mem cong Lev of cong
-- statement:
--   The Fun Obj construction uses the mem cong Lev of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NatCastSmulMemHatL.lean#L67-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NatCastSmulMemHatL.lean#L67-L85

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasLevW
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasDef
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid Matrix
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FunObj.mem_congLev_of_cong {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
    {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)} {𝔪 : Ideal (𝓞 E)} {N : ℕ}
    (hN : (N : 𝓞 E) ∈ 𝔪) {β x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hβ : IsFrame β Λ) (h1 : x ∈ UA hc J) (h2 : x ∈ St β)
    {z : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hz : ∀ i j, z i j ∈ Formalism.L2.Herm.intAf F E)
    (e : (β⁻¹ * x * β).1 - 1 = N • z) : x ∈ congLev hc J Λ 𝔪 := by sorry
