-- Prove2me | Theorems.hex_38.hex_30.Thm_UpperTheory_V_Z_Sym_Loc_isFix_map
-- name    : UpperTheory.V.Z.Sym.Loc.isFix_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:41.978128+00:00
-- url     : https://prove2.me/theorems/383025af-2a1f-58fe-9909-f8d79cd4cead
-- title:
--   Loc: is Fix map
-- statement:
--   The Loc construction uses the is Fix map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IsFixMapIff.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IsFixMapIff.lean#L44-L56

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.isFix_map {c : K} {d m d' m' : EL Δ τ} (ψ : Sp Δ τ ≃ₗ[O] Sp Δ τ) (h1 : ∀ x y, herm c m (ψ x) (ψ y) = herm c m' x y)
    (h2 : ∀ x, semi d (ψ x) = ψ (semi d' x)) {S : Set (Sp Δ τ)} (h : IsFix O c d' m' S) : IsFix O c d m (ψ '' S) := by sorry
