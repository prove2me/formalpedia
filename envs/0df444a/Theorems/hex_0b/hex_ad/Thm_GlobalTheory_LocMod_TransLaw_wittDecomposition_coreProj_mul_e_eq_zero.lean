-- Prove2me | Theorems.hex_0b.hex_ad.Thm_GlobalTheory_LocMod_TransLaw_wittDecomposition_coreProj_mul_e_eq_zero
-- name    : GlobalTheory.LocMod.TransLaw.wittDecomposition_coreProj_mul_e_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:55:52.998886+00:00
-- url     : https://prove2.me/theorems/0bad33a8-d17a-5119-a5a5-619bf231a590
-- title:
--   Trans Law: witt Decomposition core Proj mul e eq zero
-- statement:
--   The Trans Law construction uses the witt Decomposition core Proj mul e eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L166-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L166-L166

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)

theorem GlobalTheory.LocMod.TransLaw.wittDecomposition_coreProj_mul_e_eq_zero : d.q0 * d.e = 0 := by sorry
