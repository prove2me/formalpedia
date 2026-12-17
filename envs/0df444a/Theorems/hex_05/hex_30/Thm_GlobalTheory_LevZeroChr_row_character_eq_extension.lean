-- Prove2me | Theorems.hex_05.hex_30.Thm_GlobalTheory_LevZeroChr_row_character_eq_extension
-- name    : GlobalTheory.LevZeroChr.row_character_eq_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:58.92061+00:00
-- url     : https://prove2.me/theorems/053098f1-d909-5816-9f19-b40a4d7dfabe
-- title:
--   Lev Zero Chr: row character eq extension
-- statement:
--   The Lev Zero Chr construction uses the row character eq extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CentralAdaptedElementValue.lean#L114-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CentralAdaptedElementValue.lean#L114-L168

import Mathlib
import Definitions.hex_9a.hex_72.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedBy
import Definitions.hex_22.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StarCharacterSquareEq
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSupportSplitPlaces
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLevelReductionCriterion
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_1c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexZeroLevelGeneratedByLocalUnipotentsStatement
import Definitions.hex_20.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexZeroLevelCharacterEqBesselCharacterStatement
import Definitions.hex_b0.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLocalTypeDataStatement
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelTraceAdaptedTranslateStatement
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralAdaptedElementPropertyStatement
import Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralAdaptedElementValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Core.Mi ValuativeRel
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevZeroChr
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}
set_option maxHeartbeats 1000000

theorem GlobalTheory.LevZeroChr.row_character_eq_extension : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} (W : RealPack ex), PkHyp W → ∀ (u : D.what₂.Word) (f : FamCh W u) (B : SBes W.S.X W.Q.instEq u W.Q.Rl.ψ (D.sp.X 0)), Placed f B → ∀ a₀ : GA D (D.sp.X 0), IsTransportAdelicCorrection (W.S.tr u) a₀ → ∀ a ∈ GfC (D.sp.X 0), a ∈ Subgroup.center (GA D (D.sp.X 0)) → GlobalTheory.LevZero.StabAt f B a₀ a → ∀ κ : GA D (D.sp.Y 0), κ ∈ GfC (D.sp.Y 0) → finE (D.sp.Y 0) κ ∈ Formalism.L2.DIV.St (F := D.host.F) (E := D.host.E) (GlobalTheory.LevZero.frAt f B a₀ a) → Formalism.L2.DIV.rTup (F := D.host.F) (E := D.host.E) (GlobalTheory.LevZero.frAt f B a₀ a) (GlobalTheory.LevZero.datZero W) (finE (D.sp.Y 0) κ) ∈ (GlobalTheory.LevZero.datZero W).P.H → κ ∈ rowJ W.S.X W.Q.instEq → rowChi W.S.X W.Q.instEq κ = ((Formalism.L2.DIV.ext1 (GlobalTheory.LevZero.datZero W).P.H (GlobalTheory.LevZero.datZero W).P.chi (Formalism.L2.DIV.rTup (F := D.host.F) (E := D.host.E) (GlobalTheory.LevZero.frAt f B a₀ a) (GlobalTheory.LevZero.datZero W) (finE (D.sp.Y 0) κ)) : ℂˣ) : ℂ) := by sorry
