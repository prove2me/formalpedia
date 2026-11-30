-- Prove2me | Theorems.hex_1f.hex_ba.Thm_CompanionTheory_D_Inhab_TypeHW_res_coe
-- name    : CompanionTheory.D.Inhab.TypeHW.res_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:15:07.33787+00:00
-- url     : https://prove2.me/theorems/1fba4880-866b-510b-8f11-b99c1cb5fad3
-- title:
--   Type HW: res coe
-- statement:
--   The Type HW construction uses the res coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L17-L20

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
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
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeHW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem CompanionTheory.D.Inhab.TypeHW.res_coe {S : Submodule ℂ W} {π : Mx k r → (W →L[ℂ] W)} {g : Mx k r} (hg : ∀ v ∈ S, π g v ∈ S) (v : S) :
    (res S π g v : W) = π g v := by sorry
