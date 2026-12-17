-- Prove2me | Theorems.hex_25.hex_ea.Thm_P2M_GlobalTheory_FinPl_CoreIdele_exists_sumFrame__d86eb5eb42f4
-- name    : P2M_GlobalTheory_FinPl_CoreIdele_exists_sumFrame__d86eb5eb42f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:21.96149+00:00
-- url     : https://prove2.me/theorems/25eaa39d-b0aa-5e97-a5f6-bc8143fed163
-- title:
--   P2 M Global Theory Fin Pl Core Idele exists sum Frame  d86eb5eb42f4: P2 M Global Theory Fin Pl Core Idele exists sum Frame  d86eb5eb42f4
-- statement:
--   The P2 M Global Theory Fin Pl Core Idele exists sum Frame  d86eb5eb42f4 construction uses the P2 M Global Theory Fin Pl Core Idele exists sum Frame  d86eb5eb42f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSumFrame.lean#L32-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSumFrame.lean#L32-L68

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_0b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationXiZeroEqOne
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacterStatement
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineLatticeSelfDual
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFractionalIdealOfHermIdeleStatement
import Definitions.hex_ac.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealHermitianSelfDualOfLocalGeneratorStatement
import Definitions.hex_96.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIdeleChangeFinitelyManySplitPlacesStatement
import Definitions.hex_fb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSumFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.CoreIdele
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_FinPl_CoreIdele_exists_sumFrame__d86eb5eb42f4 (p : SplitPt D k) {S A L : HSp D} (o : OrthDec S A L) {ζ : Fin L.rank → D.host.E}
    (hζ : IsLineVec L ζ) {n : Type} [Fintype n] [DecidableEq n] (β : Frame p A n) :
    ∃ β₀ : Frame p S (n ⊕ Fin 1), IsSumFrame o ζ β β₀ := by sorry

alias «GlobalTheory».«FinPl».«CoreIdele».«exists_sumFrame'» := P2M_GlobalTheory_FinPl_CoreIdele_exists_sumFrame__d86eb5eb42f4
