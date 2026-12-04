-- Prove2me | Theorems.hex_1f.hex_fe.Thm_GlobalTheory_HypLattice_IsHyp_selfDual
-- name    : GlobalTheory.HypLattice.IsHyp.selfDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:16:41.407142+00:00
-- url     : https://prove2.me/theorems/1ffe59f6-e6ea-57cb-8daf-e67a8eb9ed8f
-- title:
--   Is Hyp: self Dual
-- statement:
--   The Is Hyp construction uses the self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L125-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L125-L190

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Y : HSpace E} {ρ : ℕ}
variable {U : Submodule E Y.V} {e f : Fin ρ → Y.V}

theorem GlobalTheory.HypLattice.IsHyp.selfDual (H : IsHyp Y U e f) {L : Submodule (𝓞 E) Y.V} (hfg : L.FG)
    (hsp : Submodule.span E (L : Set Y.V) = U)
    (hL : ∀ y ∈ U, y ∈ L ↔ ∀ x ∈ L, Y.hD x y ∈ (algebraMap (𝓞 E) E).range)
    {J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E} (hJ0 : ∀ i, J i ≠ 0) (hJ : ∀ i, ∀ x ∈ J i, star x ∈ J i) :
    Submodule.IsLattice E (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹) ∧
      ∀ y, y ∈ (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹) ↔
        ∀ x ∈ (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹), Y.hT x y ∈ (algebraMap (𝓞 E) E).range := by sorry
