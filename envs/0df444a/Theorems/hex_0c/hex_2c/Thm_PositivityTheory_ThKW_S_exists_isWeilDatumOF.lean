-- Prove2me | Theorems.hex_0c.hex_2c.Thm_PositivityTheory_ThKW_S_exists_isWeilDatumOF
-- name    : PositivityTheory.ThKW.S.exists_isWeilDatumOF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:59:50.629359+00:00
-- url     : https://prove2.me/theorems/0c2c9107-5955-564c-b13d-fcd106781602
-- title:
--   S: exists is Weil Datum OF
-- statement:
--   The S construction uses the exists is Weil Datum OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilPairExistence/ExistsIsWeilDatumOF.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilPairExistence/ExistsIsWeilDatumOF.lean#L37-L53

import Mathlib
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_af.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_FixedOfMem
import Definitions.hex_cc.hex_13.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRep
import Definitions.hex_99.hex_64.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IsScalarOneOfComm
import Definitions.hex_87.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBaseStatement
import Definitions.hex_15.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsIsWeilDatumOF
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.S
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.S.exists_isWeilDatumOF : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ → PositivityTheory.ThKW.LatH σ JS JT ξ₀ →
      ∀ (χS χT : (AF F ⊗[F] E)ˣ →* Circle), Formalism.IndefR.DatumF.IsHeckeCharF χS → Formalism.IndefR.DatumF.IsHeckeCharF χT →
        Formalism.IndefR.DatumF.ResEtaF χS nS → Formalism.IndefR.DatumF.ResEtaF χT nT →
        ∃ ω, Formalism.IndefR.DatumF.IsWeilDatumOF σ JS JT (fun w : InfinitePlace F => (B.emb w).1) ξ₀ B.ψ χS χT ω := by sorry
