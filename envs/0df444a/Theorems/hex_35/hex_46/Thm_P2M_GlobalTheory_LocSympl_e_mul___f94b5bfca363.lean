-- Prove2me | Theorems.hex_35.hex_46.Thm_P2M_GlobalTheory_LocSympl_e_mul___f94b5bfca363
-- name    : P2M_GlobalTheory_LocSympl_e_mul___f94b5bfca363
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:57:43.849165+00:00
-- url     : https://prove2.me/theorems/35468d95-bcd2-5dbe-a9f0-744036f32701
-- title:
--   P2 M Global Theory Loc Sympl e mul   f94b5bfca363: P2 M Global Theory Loc Sympl e mul   f94b5bfca363
-- statement:
--   The P2 M Global Theory Loc Sympl e mul   f94b5bfca363 construction uses the P2 M Global Theory Loc Sympl e mul   f94b5bfca363 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFrameHalfInverse.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFrameHalfInverse.lean#L25-L28

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSympl
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_LocSympl_e_mul___f94b5bfca363 (p : Place D k) (x : k) : p.e * p.ι x = p.ι x := by sorry

alias «GlobalTheory».«LocSympl».«e_mul_ι» := P2M_GlobalTheory_LocSympl_e_mul___f94b5bfca363
