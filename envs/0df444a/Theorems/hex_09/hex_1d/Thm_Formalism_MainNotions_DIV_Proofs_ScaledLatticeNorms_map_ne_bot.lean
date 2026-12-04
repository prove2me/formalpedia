-- Prove2me | Theorems.hex_09.hex_1d.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_map_ne_bot
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.map_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:32:56.287018+00:00
-- url     : https://prove2.me/theorems/091d8055-6637-50a9-a1e5-590942901451
-- title:
--   Scaled Lattice Norms: map ne bot
-- statement:
--   The Scaled Lattice Norms construction uses the map ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L170-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L170-L175

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.map_ne_bot {V W : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (ψ : V →ₗ[K] W) (hψ : Function.Injective ψ) {M : Submodule (𝓞 K) V} (hM : M ≠ ⊥) :
    M.map (ψ.restrictScalars (𝓞 K)) ≠ ⊥ := by sorry
