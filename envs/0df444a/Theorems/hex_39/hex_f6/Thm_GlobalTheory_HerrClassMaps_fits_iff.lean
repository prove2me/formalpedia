-- Prove2me | Theorems.hex_39.hex_f6.Thm_GlobalTheory_HerrClassMaps_fits_iff
-- name    : GlobalTheory.HerrClassMaps.fits_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:30:59.752099+00:00
-- url     : https://prove2.me/theorems/39f6730e-e9f6-5689-a07e-3cf94890994c
-- title:
--   Herr Class Maps: fits iff
-- statement:
--   The Herr Class Maps construction uses the fits iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean#L27-L33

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

theorem GlobalTheory.HerrClassMaps.fits_iff {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {j : ↥L.T →ₗ[O] M} {a : G → M →ₗ[O] M}
    {lam : G →* Multiplicative ℤ_[l]} {b z : M} {c : ↥(latticeCocycles L)} :
    Fits L j a lam b z c ↔ ∀ g, (lam g = 1 → j ⟨_, mem_T c g⟩ = -(a g b - b)) ∧
      (lam g = Multiplicative.ofAdd 1 → j ⟨_, mem_T c g⟩ = z - (a g b - b)) := by sorry
