-- Prove2me | Theorems.hex_0f.hex_12.Thm_GlobalTheory_HerrClassMaps_exists_class
-- name    : GlobalTheory.HerrClassMaps.exists_class
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:53:12.446415+00:00
-- url     : https://prove2.me/theorems/0f120172-eba7-5c65-95da-8647060164b0
-- title:
--   Herr Class Maps: exists class
-- statement:
--   The Herr Class Maps construction uses the exists class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean#L93-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean#L93-L170

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps
variable {l : ℕ} [Fact l.Prime] {G LL O V M : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  [AddCommGroup M] [Module O M]
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]

theorem GlobalTheory.HerrClassMaps.exists_class (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (j : ↥L.T →ₗ[O] M) (a : G → M →ₗ[O] M)
    (lam : G →* Multiplicative ℤ_[l]) (φ : M →ₗ[O] M)
    (hρ : ∀ x, Continuous fun g => ρ g x)
    (ja : ∀ g (t : ↥L.T), a g (j t) = j ⟨ρ g t, L.stable g t t.2⟩)
    (onto : ∀ y, ∃ b, φ b - b = y) (ker : ∀ b, φ b = b → ∃ t, b = j t)
    {Z : Type} [AddCommGroup Z] [Module O Z] (y z : Z →ₗ[O] M)
    (eu : ∀ p b, φ b - b = y p → ∃! c : ↥(latticeCocycles L), Fits L j a lam b (z p) c) :
    ∃ cl : Z →ₗ[O] LatticeCohomology L, ∀ p b c, φ b - b = y p → Fits L j a lam b (z p) c →
      Submodule.Quotient.mk c = cl p := by sorry
