-- Prove2me | Theorems.hex_32.hex_ac.Thm_GlobalTheory_UpMem_e_mul_mem_latV
-- name    : GlobalTheory.UpMem.e_mul_mem_latV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:04:47.182554+00:00
-- url     : https://prove2.me/theorems/32ac9339-530a-50eb-8a26-81354136d4b8
-- title:
--   Up Mem: e mul mem lat V
-- statement:
--   The Up Mem construction uses the e mul mem lat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UpImageIntegralMatrixMemCompletedHomLattice.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UpImageIntegralMatrixMemCompletedHomLattice.lean#L54-L74

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverseStatement
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UpImageIntegralMatrixMemCompletedHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UpMem
variable {D : D7}
open GlobalTheory.FinPl
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.UpMem.e_mul_mem_latV (q : SplitPt D k) (S : HSp D) (L : Lat S) {s : Fin S.rank → D.host.E} (hs : s ∈ L) :
    (fun j => q.e * incA D (s j)) ∈ latV S L (· = q.v) := by sorry
