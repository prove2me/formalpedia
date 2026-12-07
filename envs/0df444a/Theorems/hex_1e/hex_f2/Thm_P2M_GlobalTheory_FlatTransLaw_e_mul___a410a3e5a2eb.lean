-- Prove2me | Theorems.hex_1e.hex_f2.Thm_P2M_GlobalTheory_FlatTransLaw_e_mul___a410a3e5a2eb
-- name    : P2M_GlobalTheory_FlatTransLaw_e_mul___a410a3e5a2eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:56:00.130766+00:00
-- url     : https://prove2.me/theorems/1ef274e3-33f1-5bd3-a132-ad7f521fc80d
-- title:
--   P2 M Global Theory Flat Trans Law e mul   a410a3e5a2eb: P2 M Global Theory Flat Trans Law e mul   a410a3e5a2eb
-- statement:
--   The P2 M Global Theory Flat Trans Law e mul   a410a3e5a2eb construction uses the P2 M Global Theory Flat Trans Law e mul   a410a3e5a2eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapFreeEntryTranslationLawsBesselToJaco.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapFreeEntryTranslationLawsBesselToJaco.lean#L13-L16

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_FlatTransLaw_e_mul___a410a3e5a2eb (p : Place D k) (x : k) : p.e * p.ι x = p.ι x := by sorry

alias «GlobalTheory».«FlatTransLaw».«e_mul_ι» := P2M_GlobalTheory_FlatTransLaw_e_mul___a410a3e5a2eb
