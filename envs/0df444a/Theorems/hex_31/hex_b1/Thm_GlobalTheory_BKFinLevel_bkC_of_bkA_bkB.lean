-- Prove2me | Theorems.hex_31.hex_b1.Thm_GlobalTheory_BKFinLevel_bkC_of_bkA_bkB
-- name    : GlobalTheory.BKFinLevel.bkC_of_bkA_bkB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:26.873129+00:00
-- url     : https://prove2.me/theorems/31b12ba1-abd4-5397-8cc3-014f68a91cb0
-- title:
--   BKFin Level: bk C of bk A bk B
-- statement:
--   The BKFin Level construction uses the bk C of bk A bk B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPartCOfPartAPartBFiniteLevel.lean#L22-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPartCOfPartAPartBFiniteLevel.lean#L22-L79

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualCyclotomicStatement
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoLMk
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlochKatoQuotientPowIffReductionStatement
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeReductionModPowMemLocConstCocyclesStatement
import Definitions.hex_4d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDivisibleCoboundariesLeLocConstCocyclesAlStatement
import Definitions.hex_9d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientToDivisibleQuotientMemCocyclesStatement
import Definitions.hex_cc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoQuotientOfDivisibleImageMemStatement
import Definitions.hex_ae.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupDivisibleImageCoboundaryIffFiniteLevelStatement
import Definitions.hex_5c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLevelCupSwapCoboundaryIffStatement
import Definitions.hex_2a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoReductionsOrthogonalModPowStatement
import Definitions.hex_f0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPartCOfPartAPartBFiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BKFinLevel

theorem GlobalTheory.BKFinLevel.bkC_of_bkA_bkB : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ K : FinExt l, bkACore (P.PD K) → bkBCore (P.PD K) → Formalism.MainNotions.LocalSituation.bkC (P.PD K) := by sorry
