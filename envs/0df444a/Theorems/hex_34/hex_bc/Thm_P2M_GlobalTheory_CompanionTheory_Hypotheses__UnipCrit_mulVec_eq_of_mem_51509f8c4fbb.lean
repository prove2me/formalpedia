-- Prove2me | Theorems.hex_34.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_eq_of_mem_51509f8c4fbb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_eq_of_mem_51509f8c4fbb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:57.45464+00:00
-- url     : https://prove2.me/theorems/34bce5e9-4a05-5e6f-96bc-de1d51cd2a01
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec eq of mem 51509f8c4fbb: P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec eq of mem 51509f8c4fbb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec eq of mem 51509f8c4fbb construction uses the P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec eq of mem 51509f8c4fbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanUnitaryElementLift.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanUnitaryElementLift.lean#L21-L34

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompInfRTensorInlA
import Definitions.hex_f0.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanUnitaryElementLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnipCrit
variable {A : Type} [CommRing A] {n m : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_eq_of_mem_51509f8c4fbb (C : Matrix (Fin n) (Fin m) A) (D : Matrix (Fin m) (Fin n) A) (U : Matrix (Fin m) (Fin n) A)
    (W : Matrix (Fin n) (Fin m) A) (I : Set (Fin m)) (hDC : D * C = 0) (hUC : ∀ i j, j ∈ I → (U * C) i j = 0)
    {y : Fin n → A} (hy : y ∈ Submodule.span A ((fun i => Cᵀ i) '' I)) : (1 + C * U + W * D) *ᵥ y = y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnipCrit».«mulVec_eq_of_mem» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_eq_of_mem_51509f8c4fbb
