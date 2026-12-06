-- Prove2me | Theorems.hex_2a.hex_2e.Thm_GlobalTheory_RegSch_EmbLevel_cT_map
-- name    : GlobalTheory.RegSch.EmbLevel.cT_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:23.267673+00:00
-- url     : https://prove2.me/theorems/2a2e43ca-f67b-571d-b534-b6a73afb8b8b
-- title:
--   Emb Level: c T map
-- statement:
--   The Emb Level construction uses the c T map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepLatticeHyperbolicEmbedding.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepLatticeHyperbolicEmbedding.lean#L21-L24

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecMapResolution
import Definitions.hex_90.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KeepLatticeHyperbolicEmbedding
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Mem_CovolTransport_cT_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_UnitaryGlue_cT_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.EmbLevel
open Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* A} {τ : B →+* B} {φ : A →+* B}

theorem GlobalTheory.RegSch.EmbLevel.cT_map (hφ : ∀ x, φ (σ x) = τ (φ x)) {m p : Type} (M : Matrix m p A) :
    (cT σ M).map φ = cT τ (M.map φ) := by sorry
