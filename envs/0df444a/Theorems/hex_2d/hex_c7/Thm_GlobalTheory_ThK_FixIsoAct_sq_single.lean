-- Prove2me | Theorems.hex_2d.hex_c7.Thm_GlobalTheory_ThK_FixIsoAct_sq_single
-- name    : GlobalTheory.ThK.FixIsoAct.sq_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:24.40168+00:00
-- url     : https://prove2.me/theorems/2dc70b75-9778-55ca-be09-ea88e7b11858
-- title:
--   Fix Iso Act: sq single
-- statement:
--   The Fix Iso Act construction uses the sq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L46-L50

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneEisensteinConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FixIsoAct
variable {A : Type} [CommRing A] (c : A →+* A)

theorem GlobalTheory.ThK.FixIsoAct.sq_single {n : ℕ} (J : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    ((Pi.single i 1 : Fin n → A) ⬝ᵥ J *ᵥ fun l => c ((Pi.single j 1 : Fin n → A) l)) = J i j := by sorry
