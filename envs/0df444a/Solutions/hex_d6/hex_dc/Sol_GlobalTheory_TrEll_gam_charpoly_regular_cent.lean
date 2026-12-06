-- Prove2me | solution 1 for GlobalTheory.TrEll.gam_charpoly_regular_cent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:44.472258+00:00
-- url     : https://prove2.me/submissions/2d00b2ac-20cb-4946-866e-9ae9a17b7ed9

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_e0.hex_5f.Thm_GlobalTheory_TrEll_GamAlg_cent_gam
import Theorems.hex_8f.hex_a4.Thm_GlobalTheory_TrEll_GamAlg_charpoly_lmul
import Theorems.hex_33.hex_7a.Thm_GlobalTheory_TrEll_GamAlg_charpoly_mulMat
import Theorems.hex_de.hex_9f.Thm_GlobalTheory_TrEll_GamAlg_gam_mat
import Theorems.hex_56.hex_f3.Thm_GlobalTheory_TrEll_GamAlg_mulMat_injective
import Theorems.hex_4f.hex_03.Thm_GlobalTheory_TrEll_GamAlg_torUnit_injective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
open GamAlg
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (k : Type) [CommRing k] [Algebra F k], ∀ (x : plusUnits P k)
      (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ),
      (GlobalTheory.AdelicU.matHom k σ J (gam h)).1.charpoly = P.1.map (inclR k) ∧
      IsRegSS (GlobalTheory.AdelicU.matHom k σ J (gam h)).1 ∧ Function.Injective (torEmb h) ∧
      cent (gam h) = (torEmb h).range := by
  intro F E _ _ _ _ _ σ _ r n P J _ k _ _ x φ h
  have hcp : (GlobalTheory.AdelicU.matHom k σ J (gam h)).1.charpoly = P.1.map (inclR k) := by
    rw [gam_mat P h, charpoly_mulMat, charpoly_lmul]
  refine ⟨hcp, ?_, ?_, cent_gam x h⟩
  · change Polynomial.Separable _
    rw [hcp]
    exact (Irreducible.separable P.2.2.1).map
  · intro t s e
    apply torUnit_injective
    apply Units.ext
    apply mulMat_injective φ
    exact congrArg (fun u : HA k σ J => u.1.1) e
