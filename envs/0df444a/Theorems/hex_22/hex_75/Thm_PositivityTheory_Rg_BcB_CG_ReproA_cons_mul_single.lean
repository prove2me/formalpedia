-- Prove2me | Theorems.hex_22.hex_75.Thm_PositivityTheory_Rg_BcB_CG_ReproA_cons_mul_single
-- name    : PositivityTheory.Rg.BcB.CG.ReproA.cons_mul_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:59.603487+00:00
-- url     : https://prove2.me/theorems/2275dc24-9684-5469-9dca-7bd2b86f1389
-- title:
--   Repro A: cons mul single
-- statement:
--   The Repro A construction uses the cons mul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L35-L40

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_c9.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproA
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem PositivityTheory.Rg.BcB.CG.ReproA.cons_mul_single (n : ℕ) (z : Fin n → G) (t : G) :
    (Fin.cons 1 z : Fin (n + 1) → G) * Pi.mulSingle 0 t = Fin.cons t z := by sorry
