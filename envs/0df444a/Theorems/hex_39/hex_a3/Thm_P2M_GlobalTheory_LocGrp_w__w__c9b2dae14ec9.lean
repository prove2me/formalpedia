-- Prove2me | Theorems.hex_39.hex_a3.Thm_P2M_GlobalTheory_LocGrp_w__w__c9b2dae14ec9
-- name    : P2M_GlobalTheory_LocGrp_w__w__c9b2dae14ec9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:54:40.711928+00:00
-- url     : https://prove2.me/theorems/39a36693-3e78-551f-9617-7647f9c46347
-- title:
--   P2 M Global Theory Loc Grp w  w  c9b2dae14ec9: P2 M Global Theory Loc Grp w  w  c9b2dae14ec9
-- statement:
--   The P2 M Global Theory Loc Grp w  w  c9b2dae14ec9 construction uses the P2 M Global Theory Loc Grp w  w  c9b2dae14ec9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L129-L136

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (F₀ : Frame k S₀.rank Y)

theorem P2M_GlobalTheory_LocGrp_w__w__c9b2dae14ec9 : wγ p d F₀ * wβ p d F₀ = 1 := by sorry

alias «GlobalTheory».«LocGrp».«wγ_wβ» := P2M_GlobalTheory_LocGrp_w__w__c9b2dae14ec9
