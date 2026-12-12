-- Prove2me | Theorems.hex_24.hex_23.Thm_GlobalTheory_ChartQuot_exists_unit_det
-- name    : GlobalTheory.ChartQuot.exists_unit_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:17:35.823471+00:00
-- url     : https://prove2.me/theorems/2423f04c-c258-58f9-a5c8-ea246d418426
-- title:
--   Chart Quot: exists unit det
-- statement:
--   The Chart Quot construction uses the exists unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTwistLocalIdentity.lean#L143-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTwistLocalIdentity.lean#L143-L157

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistChainValue
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_67.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChartQuot
open GlobalTheory.FinPl GlobalTheory.FinPlLoc ValuativeRel
variable {D : D7}

theorem GlobalTheory.ChartQuot.exists_unit_det {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {Y : Type} [Fintype Y] [DecidableEq Y] {N : ℕ} (F : GlobalTheory.LocMod.Frame k N Y) (g : GL (Y ⊕ Fin 0) k)
    (hg : g ∈ GlobalTheory.SplitWeil.KO k (Y ⊕ Fin 0)) :
    ∃ d : kˣ, valuation k (d : k) = 1 ∧ (F.β * g.val.toBlocks₁₁ * F.γ).det = d := by sorry
