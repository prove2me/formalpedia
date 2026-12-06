-- Prove2me | Theorems.hex_09.hex_90.Thm_GlobalTheory_RegSch_EmbLevel_conj_mem_iff
-- name    : GlobalTheory.RegSch.EmbLevel.conj_mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:21.06851+00:00
-- url     : https://prove2.me/theorems/0990ed69-3261-540e-99e5-03b327d9143e
-- title:
--   Emb Level: conj mem iff
-- statement:
--   The Emb Level construction uses the conj mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepLatticeHyperbolicEmbedding.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KeepLatticeHyperbolicEmbedding.lean#L26-L45

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecMapResolution
import Definitions.hex_90.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KeepLatticeHyperbolicEmbedding
import Theorems.hex_2e.hex_76.Thm_Formalism_L2_Pj_DatLin_conj_mem_iff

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

theorem GlobalTheory.RegSch.EmbLevel.conj_mem_iff {n : ℕ} (b g : GL (Fin n) B) :
    b⁻¹ * g * b ∈ UJ τ (1 : Matrix (Fin n) (Fin n) B) ↔
      cT τ g.1 * (cT τ (b⁻¹).1 * (b⁻¹).1) * g.1 = cT τ (b⁻¹).1 * (b⁻¹).1 := by sorry
