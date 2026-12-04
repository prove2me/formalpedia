-- Prove2me | Theorems.hex_0b.hex_93.Thm_GlobalTheory_HypLattice_IsHyp_pairing
-- name    : GlobalTheory.HypLattice.IsHyp.pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:54:56.757576+00:00
-- url     : https://prove2.me/theorems/0b93edb0-318f-5794-bf50-c9e262518a4e
-- title:
--   Is Hyp: pairing
-- statement:
--   The Is Hyp construction uses the pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L116-L123

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing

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

theorem GlobalTheory.HypLattice.IsHyp.pairing (H : IsHyp Y U e f) (β γ β' γ' : Fin ρ → E) {w w' : Y.V} (hw : w ∈ U) (hw' : w' ∈ U) :
    Y.hT (∑ i, β' i • e i + w' + ∑ i, γ' i • f i) (∑ i, β i • e i + w + ∑ i, γ i • f i) =
      ∑ i, star (β' i) * γ i + Y.hT w' w + ∑ i, star (γ' i) * β i := by sorry
