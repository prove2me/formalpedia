-- Prove2me | Theorems.hex_0d.hex_c7.Thm_GlobalTheory_ThKLieTriple_lie_kills
-- name    : GlobalTheory.ThKLieTriple.lie_kills
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:19.24283+00:00
-- url     : https://prove2.me/theorems/0dc72527-b882-5039-b2ae-a65e079db73d
-- title:
--   Th KLie Triple: lie kills
-- statement:
--   The Th KLie Triple construction uses the lie kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeLineV.lean#L78-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeLineV.lean#L78-L140

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_d9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMatchedDescentIdentity
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKLieTriple

theorem GlobalTheory.ThKLieTriple.lie_kills : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ γ ∈ Lines σ G.V', ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ Φ₁ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      (∀ x, HasDerivAt (fun t : ℝ => om' (γ (Multiplicative.ofAdd t), 1) Φ x) (Φ₁ x) 0) → G.M'.I om' Φ₁ = 0 := by sorry
