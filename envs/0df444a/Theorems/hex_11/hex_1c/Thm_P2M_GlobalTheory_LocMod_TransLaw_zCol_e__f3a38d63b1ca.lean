-- Prove2me | Theorems.hex_11.hex_1c.Thm_P2M_GlobalTheory_LocMod_TransLaw_zCol_e__f3a38d63b1ca
-- name    : P2M_GlobalTheory_LocMod_TransLaw_zCol_e__f3a38d63b1ca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:53:43.541296+00:00
-- url     : https://prove2.me/theorems/111c7783-67de-5c20-b5bb-65837bf045e1
-- title:
--   P2 M Global Theory Loc Mod Trans Law z Col e  f3a38d63b1ca: P2 M Global Theory Loc Mod Trans Law z Col e  f3a38d63b1ca
-- statement:
--   The P2 M Global Theory Loc Mod Trans Law z Col e  f3a38d63b1ca construction uses the P2 M Global Theory Loc Mod Trans Law z Col e  f3a38d63b1ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L312-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L312-L312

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
variable {σ : ℕ} (B : BesLev D σ)

theorem P2M_GlobalTheory_LocMod_TransLaw_zCol_e__f3a38d63b1ca : (zCol B)ᴴ * B.V.gram * B.d.e' = 0 := by sorry

alias «GlobalTheory».«LocMod».«TransLaw».«zCol_e'» := P2M_GlobalTheory_LocMod_TransLaw_zCol_e__f3a38d63b1ca
