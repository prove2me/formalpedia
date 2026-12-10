-- Prove2me | Theorems.hex_39.hex_d6.Thm_P2M_GlobalTheory_Unf_mt_mem_GQ_rat__012d62405fd0
-- name    : P2M_GlobalTheory_Unf_mt_mem_GQ_rat__012d62405fd0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:41:52.580393+00:00
-- url     : https://prove2.me/theorems/39d69e2c-2db5-592b-bca2-4e80d99f2008
-- title:
--   P2 M Global Theory Unf mt mem GQ rat  012d62405fd0: P2 M Global Theory Unf mt mem GQ rat  012d62405fd0
-- statement:
--   The P2 M Global Theory Unf mt mem GQ rat  012d62405fd0 construction uses the P2 M Global Theory Unf mt mem GQ rat  012d62405fd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldNormBaseTermTranslate.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldNormBaseTermTranslate.lean#L22-L26

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_1a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnitaryOrbitActionTransitiveWithStabilizerStatement
import Definitions.hex_ad.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LintegralUnfoldSumTransitiveOrbitStatement
import Definitions.hex_27.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFundamentalDomainProdOfKernelImageStatement
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedThetaSeriesTermsLawsUnipotentRationalStatement
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_1e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldNormBaseTermTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf

theorem P2M_GlobalTheory_Unf_mt_mem_GQ_rat__012d62405fd0 {D : D7} (V : HSp D) {γ : GA D V} (hγ : γ ∈ GQ V) :
    ∃ M : Matrix (Fin V.rank) (Fin V.rank) D.host.E, mt V γ = rat M := by sorry

alias «GlobalTheory».«Unf».«mt_mem_GQ_rat'» := P2M_GlobalTheory_Unf_mt_mem_GQ_rat__012d62405fd0
