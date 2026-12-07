-- Prove2me | Theorems.hex_14.hex_6f.Thm_GlobalTheory_T_local_coefficient_tendsto_zero
-- name    : GlobalTheory.T.local_coefficient_tendsto_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:37:30.455846+00:00
-- url     : https://prove2.me/theorems/146f2bb2-27f4-534c-a4b7-06048bb1960a
-- title:
--   T: local coefficient tendsto zero
-- statement:
--   The T construction uses the local coefficient tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientTendstoZeroStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientTendstoZeroStatement.lean#L10-L13

import Mathlib
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZeroStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_coefficient_tendsto_zero : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F),
    Tendsto (fun t : Fv F v ⊗[F] E => GlobalTheory.LatVac.locCo M.co v (GlobalTheory.VanishLoc.uAt H H' v t)) (nhds 0) (nhds 0) := by sorry
