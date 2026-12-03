-- Prove2me | solution 1 for P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:46.133375+00:00
-- url     : https://prove2.me/submissions/28e3d331-890b-434a-894a-e131faec1da5

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_LB_exists_toMod_iso
import Theorems.hex_81.hex_27.Thm_GlobalTheory_LB_existsUnique_gen_of_iso
import Theorems.hex_16.hex_86.Thm_GlobalTheory_LB_invertible_sec
import Theorems.hex_b0.hex_4c.Thm_GlobalTheory_LB_exists_isGen_iff_free
import Theorems.hex_14.hex_0a.Thm_GlobalTheory_LB_lbIso_iff_nonempty_linearEquiv
import Theorems.hex_0e.hex_af.Thm_GlobalTheory_LB_exists_sec_linearEquiv
import Theorems.hex_fc.hex_26.Thm_GlobalTheory_LB_exists_isGen_of_isLocalRing
import Theorems.hex_02.hex_b3.Thm_GlobalTheory_LB_exists_isGen_of_finite_maximalSpectrum
import Theorems.hex_ce.hex_bc.Thm_GlobalTheory_LB_exists_isGen_of_uniqueFactorizationMonoid
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_LB_exists_isGen_of_isPrincipalIdealRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open LB
namespace GlobalTheory
namespace invertible_sheaves_and_modules
theorem _root_.solution.{v} :
    (∀ (X : Scheme.{0}) (F : X.Modules),
      (∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(F, U)), ∀ (V : X.Opens) (h : V ≤ U),
        Function.Bijective fun a : Γ(X, V) => a • F.presheaf.map (homOfLE h).op e) →
      ∃ L : LB X, L.IsLB ∧ Nonempty (toMod L ≅ F)) ∧
    (∀ (R : Type) [CommRing R],
      (∀ L : LB (Sp R), L.IsLB → Module.Invertible R (LB.Sec L)) ∧
      (∀ (N : Type v) [AddCommGroup N] [Module R N], Module.Invertible R N →
        ∃ L : LB (Sp R), L.IsLB ∧ Nonempty (LB.Sec L ≃ₗ[R] N)) ∧
      (∀ L : LB (Sp R), L.IsLB → ((∃ t : LB.Gen L, t.IsGen) ↔ Module.Free R (LB.Sec L))) ∧
      (∀ L M : LB (Sp R), L.IsLB → M.IsLB →
        (LBIso L M ↔ Nonempty (LB.Sec L ≃ₗ[R] LB.Sec M))) ∧
      ((IsLocalRing R ∨ Finite (MaximalSpectrum R) ∨
          (∃ _ : IsDomain R, IsPrincipalIdealRing R ∨ UniqueFactorizationMonoid R)) →
        ∀ L : LB (Sp R), L.IsLB → ∃ t : LB.Gen L, t.IsGen)) ∧
    (∀ (X : Scheme.{0}) (L M : LB X) (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ≅ toMod M),
      ∃! w : LB.Gen (LB.div M L), ∃ hw : w.IsGen, isoOfGen hL hM w hw = φ) := by
  refine ⟨fun _ => exists_toMod_iso, fun R _ => ⟨fun _ => invertible_sec,
    fun N _ _ _ => exists_sec_linearEquiv R N, fun _ => exists_isGen_iff_free,
    fun _ _ => lbIso_iff_nonempty_linearEquiv, ?_⟩, fun _ _ _ => existsUnique_gen_of_iso⟩
  rintro (_ | _ | ⟨_, _ | _⟩) L hL
  · exact exists_isGen_of_isLocalRing hL
  · exact exists_isGen_of_finite_maximalSpectrum hL
  · exact exists_isGen_of_isPrincipalIdealRing hL
  · exact exists_isGen_of_uniqueFactorizationMonoid hL
end invertible_sheaves_and_modules
end GlobalTheory
