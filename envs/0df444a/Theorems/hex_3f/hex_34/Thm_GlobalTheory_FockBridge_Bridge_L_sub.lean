-- Prove2me | Theorems.hex_3f.hex_34.Thm_GlobalTheory_FockBridge_Bridge_L_sub
-- name    : GlobalTheory.FockBridge.Bridge.L_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:50:20.611299+00:00
-- url     : https://prove2.me/theorems/3f34ee78-613c-5e69-bb8c-446bac89f130
-- title:
--   Bridge: L sub
-- statement:
--   The Bridge construction uses the L sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAMatchedIntegral.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAMatchedIntegral.lean#L65-L74

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_70.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalIdentityStatement
import Definitions.hex_7d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalIntegralStatement
import Definitions.hex_f7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationACompactIntegralStatement
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAConvergenceStatement
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAUnfoldingStatement
import Definitions.hex_69.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalZetaIdentity
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.FockBridge
open scoped Classical
open GlobalTheory GlobalTheory.FockBridge GlobalTheory.FockBridge.Bridge

theorem GlobalTheory.FockBridge.Bridge.L_sub : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a')
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F b a') (Rf₁ : FinMaps F b a'),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∀ (A : InfinitePlace F → Matrix (Fin (b + 2)) (Formalism.BasicNotions.TH.Ix (b + 2 - G.p) G.p) ℂ) (C : InfinitePlace F → Matrix (Fin (b + 2 + a')) (Formalism.BasicNotions.TH.Ix (b + 2 + a' - (G.p + G.q)) (G.p + G.q)) ℂ) (r₀ : Fin (b + 2 + a' - (G.p + G.q))) (s₀ : Fin (G.p + G.q)) (Φ : GlobalTheory.RealLift.Tens F (b + 2 - G.p) G.p (b + 2 + a' - (G.p + G.q)) (G.p + G.q) →ₗ[ℂ] SInf F (Fin (b + 2) × Fin (b + 2 + a'))), IsFockData B G.M A C Φ → IsAdaptedFrame B H' C r₀ s₀ →
      ∀ N : Submodule ℂ R.Pi, N ≤ lowPartInf B G.M R.p → KStabL B G.M om R.p G₁.W H' N →
      ∀ (w : InfinitePlace F) (Y : Formalism.BasicNotions.TH.Mat (b + 2 + a' - (G.p + G.q)) (G.p + G.q)), Formalism.BasicNotions.TH.IsKC Y →
        (∀ a, Y a (.inl r₀) = 0 ∧ Y (.inl r₀) a = 0 ∧ Y a (.inr s₀) = 0 ∧ Y (.inr s₀) a = 0) → ∀ v ∈ N, fockOp (R.p ∘ₗ Φ) w Y v ∈ N := by sorry
