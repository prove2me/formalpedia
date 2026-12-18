-- Prove2me | Theorems.hex_28.hex_5d.Thm_UpperTheory_unitaryLocalGroup_le_offPlaces_empty
-- name    : UpperTheory.unitaryLocalGroup_le_offPlaces_empty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:49:15.266638+00:00
-- url     : https://prove2.me/theorems/285d73df-f548-5f42-a5c4-3877a6447ddf
-- title:
--   Upper Theory: unitary Local Group le off Places empty
-- statement:
--   The Upper Theory construction uses the unitary Local Group le off Places empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryLocalGroupLeOffPlacesEmpty.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryLocalGroupLeOffPlacesEmpty.lean#L18-L28

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledIntegralOfLocal
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcCompFinAwayPtOfNotMem
import Definitions.hex_04.hex_16.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnitaryLocalGroupLeOffPlacesEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions UpperTheory.TP

theorem UpperTheory.unitaryLocalGroup_le_offPlaces_empty :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {X : Spc F E n} (v : Pl F), locGrp σ X v ≤ gOff σ X ∅ := by sorry
