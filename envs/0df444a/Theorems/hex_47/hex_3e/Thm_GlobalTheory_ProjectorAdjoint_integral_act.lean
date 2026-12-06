-- Prove2me | Theorems.hex_47.hex_3e.Thm_GlobalTheory_ProjectorAdjoint_integral_act
-- name    : GlobalTheory.ProjectorAdjoint.integral_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:19:03.037805+00:00
-- url     : https://prove2.me/theorems/473ef94f-b4c9-5a5b-9af2-f35b80ea1f6e
-- title:
--   Projector Adjoint: integral act
-- statement:
--   The Projector Adjoint construction uses the integral act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLiftFlagGroupInv.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLiftFlagGroupInv.lean#L44-L64

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfAdjointIdempotentPosType
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLiftFlagGroupInv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ProjectorAdjoint
open Formalism.IndefR.Lev
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S} {β : GL (Fin V.rank) (Lev.EAf D)}
  {L : LevDat D.host.E ℂ V.rank} {G : Type} [Group G] [Fintype G] {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}

theorem GlobalTheory.ProjectorAdjoint.integral_act (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ) (g : G0 L.Pg L.r) {φ ψ : GA D V → ℂ}
    (hφ : ∀ γ ∈ GQ V, ∀ x, φ (γ * x) = φ x) (hψ : ∀ γ ∈ GQ V, ∀ x, ψ (γ * x) = ψ x) (ht : HasType V β (flag1L L) ψ) :
    ∫ x in 𝓕, star (actG0 V β L g φ x) * ψ x ∂μ = ∫ x in 𝓕, star (φ x) * actG0 V β L g⁻¹ ψ x ∂μ := by sorry
