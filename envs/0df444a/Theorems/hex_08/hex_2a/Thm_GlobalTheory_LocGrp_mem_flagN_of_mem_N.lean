-- Prove2me | Theorems.hex_08.hex_2a.Thm_GlobalTheory_LocGrp_mem_flagN_of_mem_N
-- name    : GlobalTheory.LocGrp.mem_flagN_of_mem_N
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:54:31.476426+00:00
-- url     : https://prove2.me/theorems/082a4db0-3ce0-5cfc-8784-3c3556c5d357
-- title:
--   Loc Grp: mem flag N of mem N
-- statement:
--   The Loc Grp construction uses the mem flag N of mem N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L419-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L419-L426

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
variable {n : Type} [Fintype n] [DecidableEq n] {c ρ : ℕ}

theorem GlobalTheory.LocGrp.mem_flagN_of_mem_N (B : BesLev D ρ) (s : k) (FA : Frame k B.A.rank n) (F : Frame k B.V.rank (n ⊕ Fin c))
    (hF : p.IsBesFrame B s FA F) (g : GA D B.V) (q : GL (n ⊕ Fin c) k) (hq : q ∈ N k n c (ρ + 1)) (hg : p.IsLoc F g q) :
    g ∈ flagN B.d := by sorry
