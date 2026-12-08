-- Prove2me | Theorems.hex_46.hex_29.Thm_GlobalTheory_LocOm_actO_up_of_map
-- name    : GlobalTheory.LocOm.actO_up_of_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:29:44.598722+00:00
-- url     : https://prove2.me/theorems/4629757a-b06e-5bff-9e61-af417dfa7c69
-- title:
--   Loc Om: act O up of map
-- statement:
--   The Loc Om construction uses the act O up of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilVacuumLocalModelIntegralMatrixPair.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilVacuumLocalModelIntegralMatrixPair.lean#L122-L137

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_31.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSelfDualLatticeSplitPlaceDecompositionStatement
import Definitions.hex_ab.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexIntegralMatricesInSubstitutionImageStatement
import Definitions.hex_36.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilVacuumLocalModelIntegralMatrixPair
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open GlobalTheory GlobalTheory.LocOm

theorem GlobalTheory.LocOm.actO_up_of_map {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : Place D k) {S T : HSp D} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (FS : Frame k S.rank Y') (FT : Frame k T.rank Y) (a : GA D S) (A : Matrix Y' Y' k) (b : GA D T) (B : Matrix Y Y k)
    (hb : (mt T b).map p.π = FT.β * B * FT.γ) (ha : (mt S a⁻¹).map p.π = FS.β * A * FS.γ) (x : Matrix Y Y' k) :
    actO S T a b (p.up FS FT x) = p.up FS FT (B * x * A) := by sorry
