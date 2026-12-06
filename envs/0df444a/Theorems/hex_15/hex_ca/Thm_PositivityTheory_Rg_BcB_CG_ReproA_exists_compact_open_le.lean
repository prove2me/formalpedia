-- Prove2me | Theorems.hex_15.hex_ca.Thm_PositivityTheory_Rg_BcB_CG_ReproA_exists_compact_open_le
-- name    : PositivityTheory.Rg.BcB.CG.ReproA.exists_compact_open_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:01.979514+00:00
-- url     : https://prove2.me/theorems/15cad675-b2ad-5e00-870e-3349dcbb4153
-- title:
--   Repro A: exists compact open le
-- statement:
--   The Repro A construction uses the exists compact open le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L195-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L195-L202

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

theorem PositivityTheory.Rg.BcB.CG.ReproA.exists_compact_open_le (E : Type) [Field E] [NumberField E] (N : ℕ) (K : Subgroup (GL (Fin N) (Af E)))
    (hK : IsOpen (K : Set (GL (Fin N) (Af E)))) :
    ∃ K0 : Subgroup (GL (Fin N) (Af E)), K0 ≤ K ∧ IsOpen (K0 : Set (GL (Fin N) (Af E))) ∧
      IsCompact (K0 : Set (GL (Fin N) (Af E))) := by sorry
