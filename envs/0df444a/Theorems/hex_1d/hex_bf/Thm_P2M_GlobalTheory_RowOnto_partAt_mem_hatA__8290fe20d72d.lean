-- Prove2me | Theorems.hex_1d.hex_bf.Thm_P2M_GlobalTheory_RowOnto_partAt_mem_hatA__8290fe20d72d
-- name    : P2M_GlobalTheory_RowOnto_partAt_mem_hatA__8290fe20d72d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:18.833479+00:00
-- url     : https://prove2.me/theorems/1dbf46f3-7034-562c-bdb0-164d533d0c77
-- title:
--   P2 M Global Theory Row Onto part At mem hat A  8290fe20d72d: P2 M Global Theory Row Onto part At mem hat A  8290fe20d72d
-- statement:
--   The P2 M Global Theory Row Onto part At mem hat A  8290fe20d72d construction uses the P2 M Global Theory Row Onto part At mem hat A  8290fe20d72d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowReductionSurjectiveLatticeVectorsPlaces.lean#L29-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowReductionSurjectiveLatticeVectorsPlaces.lean#L29-L61

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_3c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowReductionSurjectiveLatticeVectorsPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.RowOnto
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}

theorem P2M_GlobalTheory_RowOnto_partAt_mem_hatA__8290fe20d72d (S T : HSp D) (I : Ideal (𝓞 D.host.E)) (L : Lt D.host.E T.rank) (w : AE D)
    (hw : finPart D w ∈ AddSubgroup.closure {y | ∃ a ∈ intAf D.host.F, ∃ x : 𝓞 D.host.E, x ∈ I ∧
      y = a ⊗ₜ[D.host.F] (x : D.host.E)})
    {u : WO S T} (hu : u ∈ hatA S T (tens (stdL D.host.E S.rank) L)) :
    partAt w u ∈ hatA S T (tens (stdL D.host.E S.rank) (I • L)) := by sorry

alias «GlobalTheory».«RowOnto».«partAt_mem_hatA'» := P2M_GlobalTheory_RowOnto_partAt_mem_hatA__8290fe20d72d
