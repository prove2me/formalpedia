-- Prove2me | Theorems.hex_30.hex_bf.Thm_UpperTheory_exists_place_of_splitIdempotent_cmExt
-- name    : UpperTheory.exists_place_of_splitIdempotent_cmExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:39.03416+00:00
-- url     : https://prove2.me/theorems/30bf9a41-8cd9-5945-9857-688e376fee58
-- title:
--   Upper Theory: exists place of split Idempotent cm Ext
-- statement:
--   The Upper Theory construction uses the exists place of split Idempotent cm Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsPlaceOfSplitIdempotentCmExt.lean#L73-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsPlaceOfSplitIdempotentCmExt.lean#L73-L165

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_82.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBI
import Definitions.hex_92.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalLatticeIndex
import Definitions.hex_9e.hex_e5.Def_Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsPlaceOfSplitIdempotentCmExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open UpperTheory.TP.W

theorem UpperTheory.exists_place_of_splitIdempotent_cmExt :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
        IsCMExt F E σ → ∀ e, IsSplitIdemF σ e →
        ∃ P : HeightOneSpectrum (𝓞 E), ¬ Fx σ P ∧ ev F E P e = 1 ∧ ∀ Q, Q ≠ P → ev F E Q e = 0 := by sorry
