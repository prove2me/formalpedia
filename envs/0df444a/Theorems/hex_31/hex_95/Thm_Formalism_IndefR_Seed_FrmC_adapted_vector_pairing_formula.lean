-- Prove2me | Theorems.hex_31.hex_95.Thm_Formalism_IndefR_Seed_FrmC_adapted_vector_pairing_formula
-- name    : Formalism.IndefR.Seed.FrmC.adapted_vector_pairing_formula
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:31.224696+00:00
-- url     : https://prove2.me/theorems/31951a93-5452-5976-9c95-70ab8ca01d6c
-- title:
--   Frm C: adapted vector pairing formula
-- statement:
--   The Frm C construction uses the adapted vector pairing formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L259-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L259-L305

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.IndefR.Seed.FrmC.adapted_vector_pairing_formula (R : Ranks) (pz : E) (T : ℕ) (hpz : star pz * pz = (T : E)) (lam : E) (hlam : lam + star lam = 1) (j : ℕ)
    (hjm : j < R.m) :
    (∀ i < (R.m - 1 - j) / 2, ∀ l < (R.m - 1 - j) / 2,
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) i))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam l)) = (if i = l then 1 else 0) ∧
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) i))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) l)) = 0 ∧
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam i))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam l)) = 0) ∧
    ((R.m - 1 - j) % 2 = 1 →
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz)) = -(T : E) ∧
      ∀ i < (R.m - 1 - j) / 2,
        Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) i)) = 0 ∧
        Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam i)) = 0) ∧
    ∀ x : Fin (R.N j) → E, ∀ i' < R.m - 1 - j,
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2)) (Examples₂.extLE (R.N j) (R.rankY j) x)
        ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm
          (if i' < (R.m - 1 - j) / 2 then rawE _ (R.N j) (R.m - 1 - j) i'
            else if (R.m - 1 - j) % 2 = 1 ∧ i' = (R.m - 1 - j) / 2 then rawZ _ (R.N j) (R.m - 1 - j) pz
            else rawEv _ (R.N j) (R.m - 1 - j) lam (R.m - 1 - j - 1 - i'))) = 0 := by sorry
