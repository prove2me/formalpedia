-- Prove2me | solution 1 for GlobalTheory.Published.CoverSeries.exists_of_isDSPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:45.407582+00:00
-- url     : https://prove2.me/submissions/e3fdbe05-8d41-4b2e-93aa-c5512deb86f1

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_dd.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesCoverExistsIff_7eb5d24567d9e698
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_8d.hex_58.Thm_GlobalTheory_DetSqrtCover_continuous_covU
import Theorems.hex_47.hex_6b.Thm_GlobalTheory_DetSqrtCover_isHaarMeasure_map_covU
import Theorems.hex_a4.hex_ae.Thm_GlobalTheory_Mem_Vol_exists_isFdeg_smul_of_isDS
import Theorems.hex_2f.hex_1b.Thm_GlobalTheory_RealPar_BlockOrd_cov_surj
import Theorems.hex_92.hex_50.Thm_GlobalTheory_RealPar_SqInt_continuous_covU
import Theorems.hex_10.hex_a2.Thm_GlobalTheory_RealPar_SqInt_isHaarMeasure_map_covU
import Theorems.hex_f1.hex_2a.Thm_GlobalTheory_RealPar_hasParam_iff_isDSPar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters GlobalTheory.RealPar Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CoverSeries
variable {p q n : ℕ}
namespace GlobalTheory.Published.CoverSeries
theorem _root_.solution (T : GrpData p q)
    (hM : ∀ U : URep T, Formalism.MainNotions.SchurIrreducible.IrrU U → ∃ (M : GKMod p q) (io : M.V →ₗ[ℂ] U.H), Formalism.MainNotions.SchurIrreducible.IsHCMod U M io)
    (P : SignedPar n) {e : Ix p q ≃ Fin n} (h : BlockOrd e P.sgn) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDSPar P σ) :
    ∃ R : DSRep T, HasParam R (blockPar P e) := by
  haveI : CompleteSpace H := hσ.1
  have hU := hσ.2.2.1
  have hirr : Formalism.MainNotions.SchurIrreducible.IrrU (pull h T hU) := ⟨hσ.2.1, fun S hS hst => hσ.2.2.2.1 S hS fun g hg v hv => by
    obtain ⟨x, rfl⟩ := h.cov_surj T hg
    exact hst x v hv⟩
  obtain ⟨M, io, m1, m2, m3⟩ := hM _ hirr
  haveI := SqInt.isHaarMeasure_map_covU h T
  have hμ := Measure.isMulLeftInvariant_eq_smul (T.haar.map (SqInt.covU h T)) (Formalism.REAL.muG P.sgn)
  obtain ⟨d, hd, hI⟩ := GlobalTheory.Mem.Vol.exists_isFdeg_smul_of_isDS n P.sgn P.lam H σ hσ _
    (Measure.haarScalarFactor_pos_of_isHaarMeasure (T.haar.map (SqInt.covU h T)) (Formalism.REAL.muG P.sgn))
  refine ⟨⟨pull h T hU, hirr.1, hirr.2, d, hd, fun x y => ?_, M, io, m1, m2, m3⟩, ?_⟩
  · change H at x y
    obtain ⟨i1, i2⟩ := hI x y x y
    rw [← ENNReal.smul_def, ← hμ] at i1 i2
    have hf : (fun g => coefOn (ε := P.sgn) σ x y g * star (coefOn (ε := P.sgn) σ x y g)) =
        fun g => ((‖coefOn (ε := P.sgn) σ x y g‖ ^ 2 : ℝ) : ℂ) := by
      funext g
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hf] at i1 i2
    have hm := (SqInt.continuous_covU h T).measurable.aemeasurable (μ := T.haar)
    rw [integral_map hm i1.aestronglyMeasurable] at i2
    have i3 := (integrable_map_measure i1.aestronglyMeasurable hm).1 i1
    refine ⟨i3.re.congr (Filter.Eventually.of_forall fun g => Complex.ofReal_re _), ?_⟩
    rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at i2
    have i4 : ((∫ g, ‖coefOn (ε := P.sgn) σ x y (SqInt.covU h T g)‖ ^ 2 ∂T.haar : ℝ) : ℂ) =
        ((‖x‖ ^ 2 * ‖y‖ ^ 2 / d : ℝ) : ℂ) := by
      push_cast
      exact i2
    exact_mod_cast i4
  · exact (hasParam_iff_isDSPar _ P h (σ := σ) fun _ => rfl).2 hσ
end GlobalTheory.Published.CoverSeries
