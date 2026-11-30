-- Prove2me | solution 1 for GlobalTheory.Cyc.isMat_exists_and_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:59:52.146478+00:00
-- url     : https://prove2.me/submissions/66485c09-f325-4a08-b03c-b837d53c975a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Theorems.hex_f3.hex_2b.Thm_GlobalTheory_Cyc_zCHom_apply
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_Cyc_matrices_lat
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_Cyc_continuous_coord_lat
import Theorems.hex_60.hex_be.Thm_GlobalTheory_Cyc_exists_basis_lattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), (∃ (d : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)), IsMat K LL T M A) ∧ ∀ (d : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)), IsMat K LL T M A → (∀ i j, ContinuousOn (fun σ => M σ i j) (GK K)) ∧ (∀ σ ∈ GK K, ∀ τ ∈ GK K, M (σ * τ) = M σ * M τ) ∧ M 1 = 1 ∧ (∀ σ ∈ GK K, ∀ a, M σ * A a = A a * M σ) := by
  intro l _ K LL T
  classical
  let _ : Module ℤ_[l] ↥T.L.T := zlMod LL T
  have hc : ∀ c : ℤ_[l], algebraMap (↥(OL LL)) (↥LL.1) (algebraMap ℤ_[l] (↥(OL LL)) c) =
      algebraMap ℚ_[l] (↥LL.1) (algebraMap ℤ_[l] ℚ_[l] c) := fun c => rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨d, ⟨b⟩⟩ := exists_basis_lattice (G := ↥(GK K)) LL T
    refine ⟨d, fun σ => Matrix.of fun i j =>
        if h : σ ∈ GK K then zC (b.repr (actT T.L ⟨σ, h⟩ (b j)) i) else 0,
      fun a => Matrix.of fun i j => zC (b.repr (⟨_, T.L.T.smul_mem a (b j).2⟩ : ↥T.L.T) i),
      b, fun g i j => ?_, fun a i j => rfl⟩
    show (if h : (g : GQ l) ∈ GK K then zC (b.repr (actT T.L ⟨g, h⟩ (b j)) i) else 0) = _
    exact dif_pos g.2
  · intro d M A hMA
    obtain ⟨b, hM, hA⟩ := hMA
    have key := matrices_lat (R := ℤ_[l]) (F := ℚ_[l]) (L := ↥LL.1) (zCHom l) T
      (fun g : ↥(GK K) => M g) A b (fun g i j => (hM g i j).trans (zCHom_apply _).symm)
      (fun a i j => (hA a i j).trans (zCHom_apply _).symm)
    refine ⟨fun i j => ?_, fun σ hσ τ hτ => key.1 ⟨σ, hσ⟩ ⟨τ, hτ⟩, key.2.1,
      fun σ hσ a => key.2.2 ⟨σ, hσ⟩ a⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
    have h1 := continuous_coord_lat (R := ℤ_[l]) (F := ℚ_[l]) (L := ↥LL.1) (O := ↥(OL LL)) hc T b
      (b j) i
    have h2 : Continuous (algebraMap ℚ_[l] (PadicComplex l)) := continuous_algebraMap _ _
    refine (h2.comp h1).congr fun g => ?_
    exact ((hM ⟨g.1, g.2⟩ i j).trans (zCHom_apply _).symm).symm
end GlobalTheory.Cyc
