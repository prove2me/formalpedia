-- Prove2me | Theorems.hex_38.hex_4b.Thm_GlobalTheory_LeviSplit_frame_down
-- name    : GlobalTheory.LeviSplit.frame_down
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:35:11.509497+00:00
-- url     : https://prove2.me/theorems/384b33cf-77a7-58e9-81d9-d8ac1ac3e14a
-- title:
--   Levi Split: frame down
-- statement:
--   The Levi Split construction uses the frame down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L48-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L48-L77

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_5e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFirst
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.LeviSplit
open Matrix
variable {R : Type} [CommRing R] {n n₁ k : ℕ}

theorem GlobalTheory.LeviSplit.frame_down {g : Matrix (Fin n) (Fin n) R} {h : Matrix (Fin n₁) (Fin n₁) R} {ι : Matrix (Fin n) (Fin n₁) R}
    {C' : Matrix (Fin n) (Fin (k + 1)) R} {C : Matrix (Fin n₁) (Fin k) R} {B' : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {t : R}
    {L : Matrix (Fin n₁) (Fin n) R} {Λ : Matrix (Fin (k + 1)) (Fin n) R} (hΛ : Λ * C' = 1) (hL : L * ι = 1)
    (hL0 : L *ᵥ (fun i => C' i 0) = 0)
    (hC : ∀ i j, C' i j.succ = (ι * C) i j) (hv : g *ᵥ (fun i => C' i 0) = t • fun i => C' i 0) (hι : g * ι = ι * h)
    (hB : g * C' = C' * B') : ∃ B : Matrix (Fin k) (Fin k) R, B'.det = t * B.det ∧ h * C = C * B := by sorry
