-- Prove2me | Theorems.hex_36.hex_78.Thm_GlobalTheory_Morita_morita_lattices
-- name    : GlobalTheory.Morita.morita_lattices
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:42.867989+00:00
-- url     : https://prove2.me/theorems/3678077e-757e-5586-bce3-3f24a4bba0bf
-- title:
--   Morita: morita lattices
-- statement:
--   The Morita construction uses the morita lattices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L447-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L447-L482

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe w
open GlobalTheory GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
open MatrixUnits

theorem GlobalTheory.Morita.morita_lattices (U : MatrixUnits R N ι) (a : ι) {σ : R →+* R} (F : N →ₛₗ[σ] N)
    (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) :
    (∀ i j x, U.toPi a (U.E i j x) = Pi.single i (U.toPi a x j)) ∧
    (∀ L : Submodule R N, U.IsStable L → U.spread a (U.cornerPart a L) = L) ∧
    (∀ L₀ : Submodule R (U.corner a), U.IsStable (U.spread a L₀) ∧ U.cornerPart a (U.spread a L₀) = L₀) ∧
    (∀ L : Submodule R N, U.IsStable L →
      Nonempty (L ≃ₗ[R] (ι → U.cornerPart a L)) ∧
      L.map (U.toPi a).toLinearMap = Submodule.pi Set.univ fun _ => U.cornerPart a L) ∧
    (∀ x, U.toPi a (F x) = fun i => U.cornerMap F a hF (U.toPi a x i)) ∧
    (∀ L : Submodule R N, U.IsStable L →
      ((∀ x ∈ L, F x ∈ L) ↔ ∀ y ∈ U.cornerPart a L, U.cornerMap F a hF y ∈ U.cornerPart a L) ∧
      U.IsStable (Submodule.span R (F '' L)) ∧
      U.cornerPart a (Submodule.span R (F '' L)) = Submodule.span R (U.cornerMap F a hF '' U.cornerPart a L)) ∧
    (∀ L L' : Submodule R N, U.IsStable L → U.IsStable L' →
      (∀ r : R, (∀ x ∈ L, r • x ∈ L') ↔ ∀ y ∈ U.cornerPart a L, r • y ∈ U.cornerPart a L') ∧
      Module.length R (L ⧸ L'.comap L.subtype) =
        Fintype.card ι * Module.length R (U.cornerPart a L ⧸ (U.cornerPart a L').comap (U.cornerPart a L).subtype)) ∧
    (∀ i j x, U.toPi a (U.E i j x) = (stdUnits (R := R) (U.corner a)).E i j (U.toPi a x)) ∧
    (∀ L : Submodule R N, U.IsStable L →
      (L.FG ↔ (U.cornerPart a L).FG) ∧
      ((∀ x : N, ∃ r ∈ nonZeroDivisors R, r • x ∈ L) ↔
        ∀ y : U.corner a, ∃ r ∈ nonZeroDivisors R, r • y ∈ U.cornerPart a L)) ∧
    (∀ (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K] [Module K N] [IsScalarTower R K N]
      (L : Submodule R N), Submodule.span K (L : Set N) = ⊤ ↔ ∀ x : N, ∃ r ∈ nonZeroDivisors R, r • x ∈ L) ∧
    (∃ e : {G : N →ₛₗ[σ] N // ∀ i j x, G (U.E i j x) = U.E i j (G x)} ≃ (U.corner a →ₛₗ[σ] U.corner a),
      ∀ G, e G = U.cornerMap G.1 a G.2) ∧
    (∀ (M : Type w) [AddCommGroup M] [Module R M],
      ∃ e : (stdUnits (R := R) (ι := ι) M).corner a ≃ₗ[R] M, ∀ v, e v = (v : ι → M) a) := by sorry
