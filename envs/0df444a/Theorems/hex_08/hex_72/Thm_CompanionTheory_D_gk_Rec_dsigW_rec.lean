-- Prove2me | Theorems.hex_08.hex_72.Thm_CompanionTheory_D_gk_Rec_dsigW_rec
-- name    : CompanionTheory.D.gk.Rec.dsigW_rec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:46.911069+00:00
-- url     : https://prove2.me/theorems/0872b11a-297f-5ca7-b504-db944c1cb22f
-- title:
--   Rec: dsig W rec
-- statement:
--   The Rec construction uses the dsig W rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/SmoothIrreducibility/SmoothVectorsIrreducible.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/SmoothIrreducibility/SmoothVectorsIrreducible.lean#L13-L21

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Rec
open CompanionTheory.D.Upq.Sm

theorem CompanionTheory.D.gk.Rec.dsigW_rec {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat (2 * r + k + 1) → (H →L[ℂ] H)) (W : List (Mat (2 * r + k + 1))) (v : H) :
    Formalism.MainNotions.S.dsigW (k := k) (r := r) σ W v = PI.UpqRep.dsigW (k := k) (r := r) σ W v := by sorry
