-- Prove2me | Theorems.hex_23.hex_a3.Thm_GlobalTheory_TopVanish_subsingleton_H2
-- name    : GlobalTheory.TopVanish.subsingleton_H2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:58.661256+00:00
-- url     : https://prove2.me/theorems/23a3e042-98c3-5c43-866b-a8232bdb75a7
-- title:
--   Top Vanish: subsingleton H2
-- statement:
--   The Top Vanish construction uses the subsingleton H2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L16-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L16-L50

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish

theorem GlobalTheory.TopVanish.subsingleton_H2 {N : ℕ} {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (Φ : G' ≃* G) (h1 : Continuous Φ) (h2 : Continuous Φ.symm) {O M : Type} [CommRing O] [AddCommGroup M]
    [Module O M] [Module (ZMod N) M] [TopologicalSpace M] [DiscreteTopology M] (π : Representation O G' M)
    (χ : G →* (ZMod N)ˣ) (rho : Representation (ZMod N) G M) (hrho : ∀ g m, rho g m = π (Φ.symm g) m)
    (hb : Function.Injective (ReciprocityTheory.Gal.cup20 χ rho (MonoidHom.id _)))
    (hφ : ∀ φ : M →+ ZMod N, (∀ g m, φ (π g m) = (χ (Φ g) : ZMod N) * φ m) → φ = 0) :
    Subsingleton (ReciprocityTheory.Def.H2 π ⊤) := by sorry
