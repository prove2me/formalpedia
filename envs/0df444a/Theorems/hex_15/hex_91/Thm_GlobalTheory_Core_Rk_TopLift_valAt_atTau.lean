-- Prove2me | Theorems.hex_15.hex_91.Thm_GlobalTheory_Core_Rk_TopLift_valAt_atTau
-- name    : GlobalTheory.Core.Rk.TopLift.valAt_atTau
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:25:25.267826+00:00
-- url     : https://prove2.me/theorems/1591f721-12fa-56b0-96c3-f183dd0435bb
-- title:
--   Top Lift: val At at Tau
-- statement:
--   The Top Lift construction uses the val At at Tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsMemMultT.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsMemMultT.lean#L162-L171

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
variable {D : D7} {u : D.what₂.Word} {K : ClsPTied u} (θ : InfFam D)
variable {g : Formalism.UG.UPts (sigD D) (gramP D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → FrP D → ℂ}

theorem GlobalTheory.Core.Rk.TopLift.valAt_atTau (hθ : IsInfFam θ) (h : GA D D.sp.X') (τ : D.what₂.Tau) {a : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) ℂ}
    (ha : a ∈ Formalism.QuantumDeterminants.UH (gramAt D D.sp.X' τ)) (y y' : FrP D)
    (hy : IsTr (fun ρ => (Function.update (fun _ => (1 : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) ℂ)) τ a ρ).reindex
      (finCongr (rankP D)) (finCongr (rankP D))) y' y) :
    valAt θ g h y = valAt θ g (h * atTau θ D.sp.X' τ a) y' := by sorry
