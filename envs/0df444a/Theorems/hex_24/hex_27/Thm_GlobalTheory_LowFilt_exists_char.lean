-- Prove2me | Theorems.hex_24.hex_27.Thm_GlobalTheory_LowFilt_exists_char
-- name    : GlobalTheory.LowFilt.exists_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:05:34.012817+00:00
-- url     : https://prove2.me/theorems/242750de-463f-5fe3-aa0c-9ee00fa26174
-- title:
--   Low Filt: exists char
-- statement:
--   The Low Filt construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsoLatticePartSurjectiveCoisotropicKernel.lean#L120-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsoLatticePartSurjectiveCoisotropicKernel.lean#L120-L184

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoLatticePartSurjectiveCoisotropicKernel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9d.hex_23.Thm_GlobalTheory_BiextTriv_exists_char
import Theorems.hex_4e.hex_3f.Thm_GlobalTheory_CM_LieChar_exists_char
import Theorems.hex_24.hex_ce.Thm_GlobalTheory_CubicUnit_exists_char
import Theorems.hex_02.hex_9f.Thm_GlobalTheory_IsoDesc_exists_char
import Theorems.hex_19.hex_63.Thm_GlobalTheory_NormOneChar_exists_char
import Theorems.hex_10.hex_b5.Thm_GlobalTheory_TorusInvariance_exists_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LowDat GlobalTheory.LowFilt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.exists_char {X F : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Field F] {n : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (S : AddSubgroup X) (x : X) (hx : ∀ s ∈ S, ∀ e, s ≠ x + n • e) :
    ∃ t : Multiplicative X →* Fˣ, t ^ n = 1 ∧ (∀ s ∈ S, t (Multiplicative.ofAdd s) = 1) ∧ t (Multiplicative.ofAdd x) ≠ 1 := by sorry
