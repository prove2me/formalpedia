-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.globLat_le_localization_globLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:32.293935+00:00
-- url     : https://prove2.me/submissions/48a1b3f2-e092-4d80-ad5e-732cd1e4577e

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_3f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTer
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDecorationAgreeBelow
import Theorems.hex_34.hex_ee.Thm_GlobalTheory_TwV_AwayLat_mem_localization_of_mem_localLattice
import Theorems.hex_1c.hex_8e.Thm_GlobalTheory_TwV_AwayLat_mem_locLat_iff_adelic
import Theorems.hex_98.hex_4f.Thm_GlobalTheory_TwV_AwayLat_mem_latS_globLat_iff
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj
import Theorems.hex_55.hex_b5.Thm_Formalism_UG_P_afsplit_prV_IE_ne
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_bb.hex_5f.Thm_GlobalTheory_LatticeStabLocal_prV_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayLat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.TwV.AwayLat
theorem _root_.solution (Lb : Submodule (𝓞 E) (Fin n → E)) (hf : Module.Finite (𝓞 E) Lb)
    (hs : Submodule.span E (Lb : Set (Fin n → E)) = ⊤)
    (x x₁ : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Q : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (hQ : v.asIdeal = Q.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)))
    (hx : Formalism.UG.bc (Formalism.UG.prV (E := E) v) x₁ = Formalism.UG.bc (Formalism.UG.prV (E := E) v) x) :
    Formalism.UG.CS.globLat x Lb ≤ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Formalism.UG.CS.globLat x₁ Lb) := by
  have hlat := fun g => Formalism.UG.P.global_lattice_isLattice_holds F E (Fin n) Lb hf hs g
  have hfin : ∀ g, Module.Finite (𝓞 E) (Formalism.UG.CS.globLat g Lb) := fun g => Module.Finite.iff_fg.2 (hlat g).fg
  have hq : Q.under (𝓞 F) = v := HeightOneSpectrum.ext hQ.symm
  intro z hz
  refine mem_localization_of_mem_localLattice F E n v _ (hfin x₁) (hlat x₁).span_eq_top z ?_ Q hq
  have hz' : (fun i => Formalism.UG.inclE (F := F) (v.adicCompletion F) (z i)) ∈ GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v (Formalism.UG.CS.globLat x Lb) :=
    Submodule.subset_span ⟨z, hz, rfl⟩
  rw [mem_locLat_iff_adelic v _ (hfin x₁), mem_latS_globLat_iff Lb hf hs]
  rw [mem_locLat_iff_adelic v _ (hfin x), mem_latS_globLat_iff Lb hf hs] at hz'
  set X : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F := fun i => Formalism.UG.P.afsplitIE v (Formalism.UG.inclE (F := F) (v.adicCompletion F) (z i))
  have hp : ∀ p : HeightOneSpectrum (𝓞 F),
      (fun i => Formalism.UG.prV (E := E) p ((((x₁⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ X) i)) =
        (fun i => Formalism.UG.prV (E := E) p ((((x⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ X) i)) := by
    intro p
    rw [GlobalTheory.LatticeStabLocal.prV_mulVec, GlobalTheory.LatticeStabLocal.prV_mulVec]
    by_cases hpv : p = v
    · subst hpv
      have h1 : ((x₁⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).map (Formalism.UG.prV (E := E) p) =
          ((Formalism.UG.bc (Formalism.UG.prV (E := E) p) x₁⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) := rfl
      have h2 : ((x⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).map (Formalism.UG.prV (E := E) p) =
          ((Formalism.UG.bc (Formalism.UG.prV (E := E) p) x⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) := rfl
      rw [h1, h2, map_inv, map_inv, hx]
    · rw [show (fun i => Formalism.UG.prV (E := E) p (X i)) = 0 from funext fun i => Formalism.UG.P.afsplit_prV_IE_ne v p hpv _,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
  have e : (((x₁⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ X) = (((x⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ X) := by
    funext i
    rw [← sub_eq_zero]
    refine Formalism.UG.P.afsplit_inj _ fun p => ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun (hp p) i
  rw [e]
  exact hz'
end GlobalTheory.TwV.AwayLat
