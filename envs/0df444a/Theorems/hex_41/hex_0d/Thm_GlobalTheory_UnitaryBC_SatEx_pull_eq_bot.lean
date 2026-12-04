-- Prove2me | Theorems.hex_41.hex_0d.Thm_GlobalTheory_UnitaryBC_SatEx_pull_eq_bot
-- name    : GlobalTheory.UnitaryBC.SatEx.pull_eq_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:21:57.909328+00:00
-- url     : https://prove2.me/theorems/410d323a-043a-5df9-a3f9-a6b51a52b32a
-- title:
--   Sat Ex: pull eq bot
-- statement:
--   The Sat Ex construction uses the pull eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L26-L51

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {G H : Type} [Group G] [Group H]
variable [TopologicalSpace H] {π : Submodule ℂ (G → ℂ)} {hst : ∀ x, ∀ φ ∈ π, rightReg ℂ G ℂ x φ ∈ π}
  {j : H →* G} {p : G →* H} {Z : Subgroup G}

theorem GlobalTheory.UnitaryBC.SatEx.pull_eq_bot [IsTopologicalGroup H]
    (hirr : ∀ W ≤ π, (∀ x, ∀ φ ∈ W, rightReg ℂ G ℂ x φ ∈ W) → W = ⊥ ∨ W = π)
    (hdec : ∀ x, (j (p x))⁻¹ * x ∈ Z) (hZ : ∀ x ∈ Z, ∀ h, x * j h = j h * x) (hsm : IsSmooth (pull π hst j))
    {K : Subgroup H} (hK : IsCompact (K : Set H)) {φ : π} (h0 : φ ≠ 0) (hφ : φ ∈ fixed (pull π hst j) K)
    (W : Submodule ℂ π) (hW : ∀ g, ∀ v ∈ W, pull π hst j g v ∈ W) (h : W ⊓ fixed (pull π hst j) K = ⊥) : W = ⊥ := by sorry
