-- Prove2me | Theorems.hex_47.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_NGAt_of_steps
-- name    : Formalism.MainNotions.BridgeLemma.NGAt_of_steps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:09:54.352156+00:00
-- url     : https://prove2.me/theorems/47fea7de-3967-535d-b428-8a1b94b74a11
-- title:
--   Bridge Lemma: NGAt of steps
-- statement:
--   The Bridge Lemma construction uses the NGAt of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L1242-L1253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L1242-L1253

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}

theorem Formalism.MainNotions.BridgeLemma.NGAt_of_steps (hOK : M.OK) (k c : ℕ) (C₀ C : ℝ) (hH : 1 ≤ P.Hp) (hC1 : (gainBoundConstant c C₀ : ℝ) ≤ C) (hC2 : (nongenericConstantNoGain c : ℝ) ≤ C)
    (X1 : ∀ (R : Reps P) (d0 : Datum P), NGSteps1 k R d0 c C₀)
    (X2 : ∀ (R : Reps P) (d0 : Datum P), NGSteps2 k R d0 c (fun t => ¬ BBne (H := H) t))
    (X3 : ∀ (R : Reps P) (d0 : Datum P), NGSteps2 k R d0 c (fun _ => True))
    (hE : P.PrimeTo → ∀ R : Reps P, NGEqStep' P R) : NGAt k P C := by sorry
