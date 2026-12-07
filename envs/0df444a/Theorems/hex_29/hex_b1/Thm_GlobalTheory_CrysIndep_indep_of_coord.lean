-- Prove2me | Theorems.hex_29.hex_b1.Thm_GlobalTheory_CrysIndep_indep_of_coord
-- name    : GlobalTheory.CrysIndep.indep_of_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:17.333236+00:00
-- url     : https://prove2.me/theorems/29b11441-bfb6-558b-a669-bde51948bcba
-- title:
--   Crys Indep: indep of coord
-- statement:
--   The Crys Indep construction uses the indep of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystalBasisTransportFreeOverPrism.lean#L44-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystalBasisTransportFreeOverPrism.lean#L44-L77

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_07.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCrystalCoordinates
import Definitions.hex_71.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystalCoordinatesOverBreuilKisin
import Definitions.hex_46.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalBasisTransportFreeOverPrism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysIndep

theorem GlobalTheory.CrysIndep.indep_of_coord {Z O S W B R M N ι : Type} [CommRing Z] [CommRing O] [CommRing S] [CommRing W] [CommRing B]
    [CommRing R] [Algebra Z O] [Algebra Z S] [Algebra Z W] [Algebra O R] [Module.Flat Z O] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module B N] [Fintype ι] [DecidableEq ι] {f : S →+* B} {u : M →ₛₗ[f] N}
    (hu : SemiBC u) (ρ : S →ₐ[Z] W) (hρ : Function.Injective ρ) (ψ : B →+* R)
    (hψ : ∀ z, ψ (f (algebraMap Z S z)) = algebraMap O R (algebraMap Z O z)) (D : M →+ (ι → O ⊗[Z] W))
    (hD : ∀ x i, ∃ z, Algebra.TensorProduct.map (AlgHom.id O O) ρ z = D x i)
    (hs : ∀ (s : S) x, D (s • x) = ((1 : O) ⊗ₜ[Z] ρ s) • D x) (m : O → ι → M)
    (hm : ∀ o j k, D (m o j) k = o • if k = j then 1 else 0) :
    ∃ lam : N →+ (ι → R), ∀ (Q : Type) [Fintype Q] (c : ι → Q → O) (y : ι → Q → B) (i : ι),
      lam (∑ j, ∑ q, y j q • u (m (c j q) j)) i = ∑ q, c i q • ψ (y i q) := by sorry
