-- Prove2me | Theorems.hex_42.hex_34.Thm_GlobalTheory_BKReal_PiSys_iHat_ofA
-- name    : GlobalTheory.BKReal.PiSys.iHat_ofA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:14.397689+00:00
-- url     : https://prove2.me/theorems/4234219a-36c0-5c81-8d96-18f78a9b4d2c
-- title:
--   Pi Sys: i Hat of A
-- statement:
--   The Pi Sys construction uses the i Hat of A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CrisToODToOCr.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CrisToODToOCr.lean#L132-L133

import Mathlib
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlus
import Definitions.hex_ca.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrisToODToOCr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
open GlobalTheory.BKReal.PiSys
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] {e : ℕ} [NeZero e] (O) (K : Type) [NormedField K]
  [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e)

theorem GlobalTheory.BKReal.PiSys.iHat_ofA (f : A O K) : ϖ.iHat O K (ofA O K l e f) = toOD l O (ϖ.iA O K f) := by sorry
