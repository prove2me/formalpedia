-- Prove2me | Theorems.hex_29.hex_c4.Thm_GlobalTheory_NL_IntComplex_ring_part
-- name    : GlobalTheory.NL.IntComplex.ring_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:23:25.139744+00:00
-- url     : https://prove2.me/theorems/29c45194-af30-5ed8-a25c-fd0ea86ff307
-- title:
--   Int Complex: ring part
-- statement:
--   The Int Complex construction uses the ring part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachIntegralComplexCocycleClassFinite.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachIntegralComplexCocycleClassFinite.lean#L15-L36

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_13.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrH1Description
import Definitions.hex_54.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocyclePolesFrobeniusQCrystallineStatement
import Definitions.hex_c6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachOfFrobeniusGammaStatement
import Definitions.hex_08.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IntComplex
set_option maxHeartbeats 1000000

theorem GlobalTheory.NL.IntComplex.ring_part (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) :
    let W := (HW l).W K s LL h
    (∃ w, W.γA W.gam W.Q = w * W.Q ∧ w - 1 ∈ Ideal.span {W.X}) ∧ ∃ b, W.X = letπ * b := by sorry
