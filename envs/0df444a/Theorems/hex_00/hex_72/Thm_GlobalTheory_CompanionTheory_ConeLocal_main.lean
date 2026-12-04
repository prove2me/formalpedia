-- Prove2me | Theorems.hex_00.hex_72.Thm_GlobalTheory_CompanionTheory_ConeLocal_main
-- name    : GlobalTheory.CompanionTheory.ConeLocal.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:59.511388+00:00
-- url     : https://prove2.me/theorems/007297eb-4594-54b5-be30-2e2385c366f8
-- title:
--   Cone Local: main
-- statement:
--   The Cone Local construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvProd.lean#L79-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvProd.lean#L79-L177

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_ff.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoordsStatement
import Definitions.hex_ac.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrameStatement
import Definitions.hex_f5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentativeStatement
import Definitions.hex_52.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedQuotientInjectiveMapStatement
import Definitions.hex_9a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfFormsStatement
import Definitions.hex_a7.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLiftStatement
import Definitions.hex_03.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorDifferentialRepresentativeStatement
import Definitions.hex_7d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEqStatement
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameDerivationCompatStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictMonoSnocPermEqSuccAboveStatement
import Definitions.hex_05.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvProd
import Theorems.hex_59.hex_ef.Thm_CrystallineSemistableComparison_Pb_ks_in
import Theorems.hex_e8.hex_af.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemLoc_main
import Theorems.hex_fb.hex_76.Thm_GlobalTheory_CompanionTheory_ConeLocal_DerivExt_main
import Theorems.hex_c1.hex_c4.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_main
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_CompanionTheory_ConeZcls_main
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_38.hex_07.Thm_GlobalTheory_CompanionTheory_LocGrStep_main
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal

theorem GlobalTheory.CompanionTheory.ConeLocal.main : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q]
    (n s : ℕ), n + 1 < s → ∀ (V V' : X.Opens) (hVV : V ≤ V'), IsAffineOpen V' → ∀ (c : Coord q V (n + 1)),
    letI := (strV q V).toAlgebra
    ∀ (D : Fin (n + 1) → Derivation K Γ(X, V) Γ(X, V)), (∀ k j, D k (c.t j) = if k = j then 1 else 0) →
    ∃ φ : HQ (KS q s {V}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1) →ₗ[K] Γ(X, V), Function.Injective φ ∧
      (∀ (g : Fin (n + 1) → Γ(X, V')), (∀ k, IsUnit (g k)) → ∀ ĝ : Fin (n + 1) → ∀ T : (KS q s {V'}).FullSubcategory, T.obj.B, (∀ k T, Ideal.Quotient.mk T.obj.J (ĝ k T) = ev T.obj (ks_in q s V' _ T.property) (g k)) → ∀ x : HQ (KS q s {V'}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1),
        Rep (sFil (KS q s {V'}) ((n : ℤ) + 1)) (sFil (KS q s {V'}) ((n : ℤ) + 1 + 1))
          (cupListC (sP (KS q s {V'})).A fun k => dlogC (KS q s {V'}) s (ĝ k)) x →
        φ (resKS q s hVV _ _ _ x) = Ring.inverse (∏ k, rs hVV (g k)) * (Matrix.of fun k l => D k (rs hVV (g l))).det ∨
        φ (resKS q s hVV _ _ _ x) = -(Ring.inverse (∏ k, rs hVV (g k)) * (Matrix.of fun k l => D k (rs hVV (g l))).det)) ∧
      (∀ ω : HQ (KS q s {V'}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1),
        φ (resKS q s hVV _ _ _ ω) ∈ jacSpan hVV (RingHom.id _) (fun k => D k) id) ∧
      ∀ (f : CH.Cn (CH.modF (sP (KS q s {V'})).A) n), (∀ σ, f σ ∈ (sFil (KS q s {V'}) n).S _) →
        (∀ σ, CH.d _ n f σ ∈ (sFil (KS q s {V'}) ((n : ℤ) + 1)).S _) →
        ∀ x : HQ (KS q s {V'}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1),
        Rep (sFil (KS q s {V'}) ((n : ℤ) + 1)) (sFil (KS q s {V'}) ((n : ℤ) + 1 + 1)) (CH.d _ n f) x →
        ∃ η : Fin (n + 1) → Γ(X, V), (∀ k, η k ∈ jacSpan hVV (RingHom.id _) (fun k => D k) (Fin.succAbove k)) ∧
          φ (resKS q s hVV _ _ _ x) = ∑ k : Fin (n + 1), (-1 : Γ(X, V)) ^ (k : ℕ) * D k (η k) := by sorry
