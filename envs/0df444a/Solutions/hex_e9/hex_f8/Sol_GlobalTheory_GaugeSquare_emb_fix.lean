-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.emb_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:14.345595+00:00
-- url     : https://prove2.me/submissions/7ef3dfd9-6e1a-43c4-a3aa-883173f29e0a

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_26.hex_51.Thm_GlobalTheory_GaugeSquare_ratTup_one
import Theorems.hex_ac.hex_34.Thm_GlobalTheory_GaugeSquare_mem_stab
import Theorems.hex_46.hex_7a.Thm_GlobalTheory_GaugeSquare_emb_apply
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_GaugeSquare_symm_rel
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]
variable {M : ℕ} {J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E} {x : Fin 1 → Fin (M + 1 + 1) → E}
  {B : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E} {J₁ : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
  {y : Fin 1 → Fin (M + 1) → E} {C : Matrix (Fin (M + 1)) (Fin M) E}
  {J₀ : Matrix (Fin M) (Fin M) E}
variable {R} {e : Hstab R σ J x ≃* HA R σ J₁} {e' : Hstab R σ J₁ y ≃* HA R σ J₀}
namespace GlobalTheory.GaugeSquare
theorem _root_.solution (he : ∀ g : Hstab R σ J x, FrameRelR R σ J J₁ B (g : HA R σ J) (e g))
    (h : HA R σ J₀) :
    emb R e e' h • ratTup (F := F) R ![x 0, B *ᵥ y 0] = ratTup (F := F) R ![x 0, B *ᵥ y 0] := by
  funext a
  fin_cases a
  · exact (mem_stab R x _).1 (e.symm (e'.symm h : HA R σ J₁)).2
  · show mt R (emb R e e' h) *ᵥ ratTup (F := F) R ![x 0, B *ᵥ y 0] 1 =
      ratTup (F := F) R ![x 0, B *ᵥ y 0] 1
    rw [ratTup_one, Matrix.mulVec_mulVec, emb_apply, symm_rel he, ← Matrix.mulVec_mulVec,
      (mem_stab R y _).1 (e'.symm h).2]
end GlobalTheory.GaugeSquare
