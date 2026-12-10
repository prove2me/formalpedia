-- Prove2me | Theorems.hex_12.hex_8c.Thm_GRHReadable_New_exists_sorted_of_detChar
-- name    : GRHReadable.New.exists_sorted_of_detChar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:29:30.557087+00:00
-- url     : https://prove2.me/theorems/128cf147-299a-58d3-9e78-ba2c931d34e0
-- title:
--   GRHReadable.New.exists_sorted_of_detChar: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Function.GRHReadable.Matrix.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.IsLocalRing _root_.MulChar _root_.Fintype _root_.Submodule _root_.Pi _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.Polynomial`, `open scoped _root_.WithZero`):
--
--   ```lean
--   lemma New.exists_sorted_of_detChar {F : Type*} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]]
--       {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ} {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ}
--       (hϖ : v ϖ.val = WithZero.exp (-1))
--       [∀ z : ρ, Module.Finite ℂ ((cyclicSpan ρ.ρ z).submoduleOf (levelSpace ρ.ρ proIwahori 1))]
--       (hB : IsUnitary ρ.ρ B) {n : Type*} {r : ℕ} {χ : Fin r → MulChar 𝓀[F] ℂ} [Fintype n]
--       [DecidableEq n] (e : n ≃ Fin N) (hχ : Injective χ) {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N)
--       (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
--       {s : GL n 𝓀[F] → intGL n 𝒪[F]} (h_lift : ∀ g : GL n 𝓀[F], intGL.map (residue 𝒪[F]) (s g) = g)
--       (h_sum_ne : ∑ᶠ g : GL n 𝓀[F],
--           star ((∏ a : Fin r, (detChar (χ a)).rankPart (m a)).evalGL g) •
--             ρ (reindexGL e (s g).val) x ≠ 0) :
--       ∃ y ∈ cyclicSpan ρ.ρ x, ∃ (θ : Fin N → Fˣ →* ℂˣ) (c : Fin N → Fin r),
--         IsIwahoriEigen ρ (torusChar θ) y ∧
--         (Antitone fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∧
--         (∀ a : Fin r, card {i : Fin N // c i = a} = m a) ∧
--         ∀ (t : Fˣ) (ht_unit : v t.val = 1) (i : Fin N),
--           (θ i t : ℂ) = χ (c i) (residue 𝒪[F] ⟨t, ht_unit.le⟩)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.intGL`, `GRHReadable.New.levelSpace` and `GRHReadable.New.intGL.map` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.IsSmoothRep` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.reindexGL` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.Hall` and `GRHReadable.New.Hall.rankPart` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.IsUnitary` (definitions bundle `GRHReadableT019` of this split); `GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions`, `GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions` and `GRHReadable.New.torusChar` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.New.instCommRingHall` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.Hall.evalGL` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.detChar` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.proIwahori` (definitions bundle `GRHReadableT033` of this split); `GRHReadable.New.IsIwahoriEigen` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.cyclicSpan` (definitions bundle `GRHReadableT068` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.GaloisRep.Attached.isLabelledAt` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_1a.hex_fd.Def_GRHReadableT059
import Definitions.hex_20.hex_53.Def_GRHReadableT068

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section ExponentOfLabel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.IsLocalRing _root_.MulChar _root_.Fintype _root_.Submodule _root_.Pi _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.Polynomial
open scoped _root_.WithZero

attribute [local instance low] Fintype.ofFinite

lemma New.exists_sorted_of_detChar {F : Type*} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]]
    {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ} {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    [∀ z : ρ, Module.Finite ℂ ((cyclicSpan ρ.ρ z).submoduleOf (levelSpace ρ.ρ proIwahori 1))]
    (hB : IsUnitary ρ.ρ B) {n : Type*} {r : ℕ} {χ : Fin r → MulChar 𝓀[F] ℂ} [Fintype n]
    [DecidableEq n] (e : n ≃ Fin N) (hχ : Injective χ) {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N)
    (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
    {s : GL n 𝓀[F] → intGL n 𝒪[F]} (h_lift : ∀ g : GL n 𝓀[F], intGL.map (residue 𝒪[F]) (s g) = g)
    (h_sum_ne : ∑ᶠ g : GL n 𝓀[F],
        star ((∏ a : Fin r, (detChar (χ a)).rankPart (m a)).evalGL g) •
          ρ (reindexGL e (s g).val) x ≠ 0) :
    ∃ y ∈ cyclicSpan ρ.ρ x, ∃ (θ : Fin N → Fˣ →* ℂˣ) (c : Fin N → Fin r),
      IsIwahoriEigen ρ (torusChar θ) y ∧
      (Antitone fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∧
      (∀ a : Fin r, card {i : Fin N // c i = a} = m a) ∧
      ∀ (t : Fˣ) (ht_unit : v t.val = 1) (i : Fin N),
        (θ i t : ℂ) = χ (c i) (residue 𝒪[F] ⟨t, ht_unit.le⟩) := by
  sorry

end ExponentOfLabel
end GRHReadable
end
