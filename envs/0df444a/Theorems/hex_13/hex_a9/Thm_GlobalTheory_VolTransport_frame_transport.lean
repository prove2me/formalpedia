-- Prove2me | Theorems.hex_13.hex_a9.Thm_GlobalTheory_VolTransport_frame_transport
-- name    : GlobalTheory.VolTransport.frame_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:49:07.443501+00:00
-- url     : https://prove2.me/theorems/13a940df-8a47-5760-98da-3c61b6b55fc2
-- title:
--   Vol Transport: frame transport
-- statement:
--   The Vol Transport construction uses the frame transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L174-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L174-L181

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VolTransport
open Formalism.UG
variable {E : Type} [Field E] {σ : E →+* E} {M N : ℕ} {J : Matrix (Fin M) (Fin M) E}
  {J' : Matrix (Fin N) (Fin N) E} {T : Matrix (Fin N) (Fin M) E} {T' : Matrix (Fin M) (Fin N) E}

theorem GlobalTheory.VolTransport.frame_transport (h : IsoPair σ J J' T T') (τ : E →+* ℂ)
    (hτ : ∀ a, τ (σ a) = starRingEnd ℂ (τ a)) {ι : Type} [Fintype ι] (S : Matrix ι ι ℂ)
    (A : Matrix ι (Fin N) ℂ) (hA : Aᴴ * S * A = J'.map τ) :
    (A * T.map τ)ᴴ * S * (A * T.map τ) = J.map τ := by sorry
