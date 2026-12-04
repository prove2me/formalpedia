-- Prove2me | Theorems.hex_0a.hex_de.Thm_GlobalTheory_BotPairSmall_CvEig_exists_nat_clear
-- name    : GlobalTheory.BotPairSmall.CvEig.exists_nat_clear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:26:53.82193+00:00
-- url     : https://prove2.me/theorems/0adecd12-ec69-524d-b5b2-98a68425e5e7
-- title:
--   Cv Eig: exists nat clear
-- statement:
--   The Cv Eig construction uses the exists nat clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilSkewIdealLatticeUnitVectorUnimodularEigen.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilSkewIdealLatticeUnitVectorUnimodularEigen.lean#L34-L43

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_af.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilSkewIdealLatticeUnitVectorUnimodularEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.CvEig
variable {D : D7}

theorem GlobalTheory.BotPairSmall.CvEig.exists_nat_clear {N : ℕ} (P : Matrix (Fin N) (Fin N) (AE D)) :
    ∃ n : ℕ, 0 < n ∧ ∀ s : Fin N → AE D, (∀ j, s j ∈ OhE D) →
      ∀ i, P.mulVec (fun j => (n : AE D) * s j) i ∈ OhE D := by sorry
