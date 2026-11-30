-- Prove2me | Theorems.hex_1e.hex_c1.Thm_GlobalTheory_CompanionTheory_PerfFil_GradedFiltration_dividedXi_mem_filtration
-- name    : GlobalTheory.CompanionTheory.PerfFil.GradedFiltration.dividedXi_mem_filtration
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:08:15.080135+00:00
-- url     : https://prove2.me/theorems/1ec1e26b-7de8-531f-ba96-b6386e624613
-- title:
--   Graded Filtration: divided Xi mem filtration
-- statement:
--   The Graded Filtration construction uses the divided Xi mem filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFiltrationGeneratedByDividedXi.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFiltrationGeneratedByDividedXi.lean#L17-L18

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_3a.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineGradedPiecesDescriptionStatement
import Definitions.hex_c0.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSaturatedStatement
import Definitions.hex_4d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFiltrationGeneratedByDividedXi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
open GlobalTheory.CompanionTheory.PerfFil.GradedFiltration

theorem GlobalTheory.CompanionTheory.PerfFil.GradedFiltration.dividedXi_mem_filtration {l : ℕ} [Fact l.Prime] (A : PAlg l) (r : ℕ) : A.dxi0 r ∈ A.Fil0 r := by sorry
