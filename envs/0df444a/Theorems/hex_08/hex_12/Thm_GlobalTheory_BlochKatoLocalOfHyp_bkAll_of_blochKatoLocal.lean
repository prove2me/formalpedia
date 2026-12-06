-- Prove2me | Theorems.hex_08.hex_12.Thm_GlobalTheory_BlochKatoLocalOfHyp_bkAll_of_blochKatoLocal
-- name    : GlobalTheory.BlochKatoLocalOfHyp.bkAll_of_blochKatoLocal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:34:08.102479+00:00
-- url     : https://prove2.me/theorems/08120846-d1fa-5860-a3d3-3b989da32ebe
-- title:
--   Bloch Kato Local Of Hyp: bk All of bloch Kato Local
-- statement:
--   The Bloch Kato Local Of Hyp construction uses the bk All of bloch Kato Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoLocalAllPrimesOfBlochKato.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoLocalAllPrimesOfBlochKato.lean#L18-L25

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimOfQlDimensionFormulaStatement
import Definitions.hex_2b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorOfRationalLocalDualityStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorOfIntegralLocalDualityStatement
import Definitions.hex_61.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPartCOfPartAPartBFiniteLevelStatement
import Definitions.hex_aa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllPrimesOfBlochKato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BlochKatoLocalOfHyp

theorem GlobalTheory.BlochKatoLocalOfHyp.bkAll_of_blochKatoLocal (hBK : GlobalTheory.Published.BlochKatoLocal) (hTD : Formalism.GaloisCohomology.LocalTateDualityK)
    (hEC : Formalism.GaloisCohomology.LocalEulerCharK) (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (hT : LocTied l P AI) (K : FinExt l) : Formalism.MainNotions.LocalSituation.bkAll (P.PD K) := by sorry
