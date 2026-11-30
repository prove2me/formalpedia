-- Prove2me | Theorems.hex_41.hex_bf.Thm_UpperTheory_V_Z_Sym_Loc_CP_Bf_int
-- name    : UpperTheory.V.Z.Sym.Loc.CP.Bf_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:54.365143+00:00
-- url     : https://prove2.me/theorems/41bf93da-6a45-5fd9-8fed-457fc1da4324
-- title:
--   CP: Bf int
-- statement:
--   The CP construction uses the Bf int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/IsUnimodularCliffordLatticeStabilizer.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/IsUnimodularCliffordLatticeStabilizer.lean#L53-L81

import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
variable {c t s : K} {ε : Oˣ} {β : Etau K τ}
omit [IsDomain O] [IsDiscreteValuationRing O]

theorem UpperTheory.V.Z.Sym.Loc.CP.Bf_int (L2 : IsUnit (2 : O)) (hc : c = (τ ^ 2 - 4) * algebraMap O K ε * s ^ 2) (hβ : QuadraticAlgebra.norm β * algebraMap O K ε * s ^ 2 = 2 * t)
    {y₁ y₂ : Etau K τ} (hg : (y₂ * star y₁).im ≠ 0) {Λ : Set (Etau K τ)}
    (h : ∀ b, b ∈ Λ ↔ ∃ p q : O, b = algebraMap O K p • y₁ + algebraMap O K q • y₂) {v w : K × Etau K τ} (hv : v ∈ S0 s β Λ) (hw : w ∈ S0 s β Λ) :
    Bf τ c t v w ∈ (algebraMap O K).range := by sorry
