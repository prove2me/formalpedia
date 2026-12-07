-- Prove2me | Theorems.hex_32.hex_3f.Thm_GlobalTheory_LocPair_locCo_pair
-- name    : GlobalTheory.LocPair.locCo_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:27.204195+00:00
-- url     : https://prove2.me/theorems/323f943e-a348-579c-b485-1016413e1172
-- title:
--   Loc Pair: loc Co pair
-- statement:
--   The Loc Pair construction uses the loc Co pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientIdeleScaling.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientIdeleScaling.lean#L40-L44

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.LatVac

theorem GlobalTheory.LocPair.locCo_pair {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F} {κ : Type} [Fintype κ]
    (co : GlobalTheory.WeilM.Darboux B κ) (v : Pl F) (w w' : W) :
    (locCo co v w).1 ⬝ᵥ (locCo co v w').2 - (locCo co v w').1 ⬝ᵥ (locCo co v w).2 = evFin F v (B w w') := by sorry
