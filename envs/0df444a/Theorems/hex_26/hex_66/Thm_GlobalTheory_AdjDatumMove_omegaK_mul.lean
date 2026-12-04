-- Prove2me | Theorems.hex_26.hex_66.Thm_GlobalTheory_AdjDatumMove_omegaK_mul
-- name    : GlobalTheory.AdjDatumMove.omegaK_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:05.986181+00:00
-- url     : https://prove2.me/theorems/26664c3e-afdb-5f48-94a3-4ef31b3a703b
-- title:
--   Adj Datum Move: omega K mul
-- statement:
--   The Adj Datum Move construction uses the omega K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L131-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L131-L153

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {D : D7}

theorem GlobalTheory.AdjDatumMove.omegaK_mul {n r : ℕ} (hr : r ≤ n) (Pg : Finset (Pl D.host.E)) (G : ∀ PP : Pl D.host.E, GL (Fin n) (kP PP))
    (H : ∀ PP : Pl D.host.E, GL (Fin r) (kP PP)) (hG : ∀ PP ∈ Pg, G PP ∈ blockTri (blk2 r))
    (hGH : ∀ PP ∈ Pg, upperLeftBlock hr (G PP) = H PP) (u : ∀ PP : Pl D.host.E, Matrix (Fin n) (Fin r) (kP PP)) :
    omegaK Pg (fun PP => (G PP).val * u PP * ((H PP)⁻¹).val) = omegaK Pg u := by sorry
