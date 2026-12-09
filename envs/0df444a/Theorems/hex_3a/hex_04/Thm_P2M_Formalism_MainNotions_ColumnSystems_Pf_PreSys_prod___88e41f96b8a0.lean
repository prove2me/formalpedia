-- Prove2me | Theorems.hex_3a.hex_04.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_prod___88e41f96b8a0
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_prod___88e41f96b8a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:42:26.86949+00:00
-- url     : https://prove2.me/theorems/3a04a885-c1ac-5d5f-a80b-cde9a78db333
-- title:
--   P2 M Formalism Main Notions Column Systems Pf Pre Sys prod   88e41f96b8a0: P2 M Formalism Main Notions Column Systems Pf Pre Sys prod   88e41f96b8a0
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf Pre Sys prod   88e41f96b8a0 construction uses the P2 M Formalism Main Notions Column Systems Pf Pre Sys prod   88e41f96b8a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SumMulLe.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SumMulLe.lean#L33-L35

import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_ac.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SumMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mu : ℝ} {β : GlobalTheory X}
  {L : LvDat C0 CE1 CE2 mu X β} {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)} {Std : MonH X}

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_prod___88e41f96b8a0 (P : PreSys C0 CE1 CE2 X O w mu β L G Std) (F : P.κ → RHH O X) :
    ∏ a, F a = (∏ j, ∏ a, F (Sum.inl ⟨j, a⟩)) * ((∏ j, ∏ i, F (Sum.inr (Sum.inl ⟨j, i⟩))) * ∏ a, F (Sum.inr (Sum.inr a))) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«PreSys».«prod_κ» := P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_prod___88e41f96b8a0
