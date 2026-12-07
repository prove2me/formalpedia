-- Prove2me | Theorems.hex_12.hex_71.Thm_GlobalTheory_Core_Rk_TopLift_exists_mem_multT
-- name    : GlobalTheory.Core.Rk.TopLift.exists_mem_multT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:20.993954+00:00
-- url     : https://prove2.me/theorems/1271a1c8-add8-5880-b0a0-fbae6672af89
-- title:
--   Top Lift: exists mem mult T
-- statement:
--   The Top Lift construction uses the exists mem mult T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsMemMultT.lean#L198-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsMemMultT.lean#L198-L228

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
import Definitions.hex_4f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMemMultT
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TopLift
open GlobalTheory.Mem.ColAd Filter Topology

theorem GlobalTheory.Core.Rk.TopLift.exists_mem_multT : ∀ (D : D7) (u : D.what₂.Word) (K : ClsPTied u) (θ : InfFam D), IsInfFam θ → ∀ (S : D.what₂.Tau → SPar) (M : DSModel D.sp.X' S) (j : SmT M →ₗ[ℂ] (FrP D → ℂ)), IsJ u M j → ∀ (J : Set (GA D D.sp.X')) (χ : GA D D.sp.X' → ℂ), TopLev K J χ → (letI := tensTopL (F := D.host.F) (E := D.host.E) (FiniteAdeleRing (𝓞 D.host.F) D.host.F); IsOpen {x : Formalism.UG.UPts (sigD D) (gramP D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) | ∃ hx : x.1 ∈ K.lev.U, K.lev.chi ⟨x.1, hx⟩ = 1}) → ∀ (Bf : (FrP D → ℂ) →ₗ⋆[ℂ] (FrP D → ℂ) →ₗ[ℂ] ℂ), (∀ a : D.what₂.Tau → Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) ℂ, (∀ τ, a τ ∈ Formalism.QuantumDeterminants.UH (gramAt D D.sp.X' τ)) → ∀ f f' f₁ f₁' : FrP D → ℂ, f ∈ ValC (gramC (gramP D) (embT D)) (sgT u) → f' ∈ ValC (gramC (gramP D) (embT D)) (sgT u) → (∀ y y' : FrP D, IsTr (fun τ => (a τ).reindex (finCongr (rankP D)) (finCongr (rankP D))) y' y → f₁ y = f y' ∧ f₁' y = f' y') → Bf f₁ f₁' = Bf f f') → ∀ g ∈ AdForms K.lev (embT D) (sgT u), ∃ T ∈ MultT θ M J χ, ∀ (c : (D.fm u).clsP) (v : SmT M) (h : GA D D.sp.X'), HasMat h (K.y c).1 → T v h = Bf (g (K.y c)) (j v) := by sorry
