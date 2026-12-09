-- Prove2me | Theorems.hex_0d.hex_42.Thm_PositivityTheory_PRW_GKD_paired_of_dualSubC_eq
-- name    : PositivityTheory.PRW.GKD.paired_of_dualSubC_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:25:11.308124+00:00
-- url     : https://prove2.me/theorems/0d424674-cfcb-5fda-8e62-b427ab66fb3a
-- title:
--   GKD: paired of dual Sub C eq
-- statement:
--   The GKD construction uses the paired of dual Sub C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/GelfandKazhdanDuality/GelfandKazhdanDualOfHyp.lean#L66-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/GelfandKazhdanDuality/GelfandKazhdanDualOfHyp.lean#L66-L109

import Mathlib
import Definitions.hex_7a.hex_ab.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_PairingL2
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_c3.hex_f9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotPairedId_4a8da4550ff712ff
import Definitions.hex_3d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMemStatement
import Definitions.hex_e3.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalisedStatement
import Definitions.hex_94.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAllStatement
import Definitions.hex_5e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugateInverseRightActionStatement
import Definitions.hex_44.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverseStatement
import Definitions.hex_cc.hex_0d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_LieSkew
import Definitions.hex_03.hex_4d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitarisableLocalReps_IsUnitarisableLocRep
import Definitions.hex_08.hex_bc.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_GelfandKazhdanDualOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.GKD
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.PRW.GKD.paired_of_dualSubC_eq (hB : GlobalTheory.Published.CuspFormsBoundedGL) {π : CuspSub E a} (hπ : IsNormalised π)
    (h : (dualSubC π).V = π.V) : Paired π π invTOp := by sorry
