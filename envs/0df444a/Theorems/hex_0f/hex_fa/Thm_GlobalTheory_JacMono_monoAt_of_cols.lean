-- Prove2me | Theorems.hex_0f.hex_fa.Thm_GlobalTheory_JacMono_monoAt_of_cols
-- name    : GlobalTheory.JacMono.monoAt_of_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:44.183952+00:00
-- url     : https://prove2.me/theorems/0ffa329b-4691-5bdc-ae32-4edf6866c7bd
-- title:
--   Jac Mono: mono At of cols
-- statement:
--   The Jac Mono construction uses the mono At of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MonoAtOfJacFrame.lean#L159-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MonoAtOfJacFrame.lean#L159-L206

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnits
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MonoAtOfJacFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.RootEx GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SplitWeil GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV MonoAt idAt intAt colMul Lat SplitPt Pl)
open GlobalTheory.IwaPlace GlobalTheory.IwaDecomp GlobalTheory.FinPl.FrameLat
noncomputable section
open GlobalTheory GlobalTheory.JacMono
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (q : SplitPt D k)
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀}
variable {Y Y₀ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀]

theorem GlobalTheory.JacMono.monoAt_of_cols (hL : IsSelfDualC S L) (hL₀ : IsSelfDualC S₀ L₀) {F : Frame k S.rank Y} {F₀ : Frame k S₀.rank Y₀}
    (h : IntIn q S F L) (h₀ : IntIn q S₀ F₀ L₀)
    (cover : ∀ c, (∃ a, colAt q F c = d.j0 *ᵥ colAt q F₀ a) ∨
      (∃ i t, valuation k t = 1 ∧ colAt q F c = colMul d.jX i (q.sec t)) ∨
      ∃ i t, valuation k t = 1 ∧ colAt q F c = colMul d.jY i (q.sec t))
    (c0 : ∀ a, ∃ c, colAt q F c = d.j0 *ᵥ colAt q F₀ a)
    (cX : ∀ i, ∃ c t, valuation k t = 1 ∧ colAt q F c = colMul d.jX i (q.sec t))
    (cY : ∀ i, ∃ c t, valuation k t = 1 ∧ colAt q F c = colMul d.jY i (q.sec t)) : MonoAt d L L₀ q.v := by sorry
