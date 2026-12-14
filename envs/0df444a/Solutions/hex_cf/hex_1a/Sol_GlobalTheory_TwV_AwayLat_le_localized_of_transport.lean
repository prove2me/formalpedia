-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.le_localized_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:51:43.263932+00:00
-- url     : https://prove2.me/submissions/4c35c8fc-eb70-49c3-95aa-82cf95d56d03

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
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (iE : K ≃+* K') {m : ℕ}

theorem solution (N N₁ : Submodule (𝓞 K) (Fin m → K)) (P : HeightOneSpectrum (𝓞 K))
    (h : Submodule.span (𝓞 K') ((fun (x : Fin m → K) (i : Fin m) => iE (x i)) '' (N₁ : Set (Fin m → K))) ≤
      Formalism.HermitianLatticesTheory.localization₂ (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv iE) P).asIdeal
        (Submodule.span (𝓞 K') ((fun (x : Fin m → K) (i : Fin m) => iE (x i)) '' (N : Set (Fin m → K))))) :
    N₁ ≤ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by
  intro x hx
  set σ : 𝓞 K ≃+* 𝓞 K' := RingOfIntegers.mapRingEquiv iE with hσ
  have hT_smul : ∀ (c : 𝓞 K) (y : Fin m → K),
      (fun i => iE ((c • y) i)) = σ c • (fun i => iE (y i)) := by
    intro c y
    funext i
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul]
    rfl
  have hspan : ∀ z ∈ Submodule.span (𝓞 K')
      ((fun (x : Fin m → K) (i : Fin m) => iE (x i)) '' (N : Set (Fin m → K))),
      ∃ y ∈ N, z = fun i => iE (y i) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨y, hy, rfl⟩
    | zero =>
      refine ⟨0, N.zero_mem, ?_⟩
      funext i
      simp only [Pi.zero_apply, map_zero]
    | add z w _ _ hz hw =>
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨y', hy', rfl⟩ := hw
      refine ⟨y + y', N.add_mem hy hy', ?_⟩
      funext i
      simp only [Pi.add_apply, map_add]
    | smul c z _ hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨σ.symm c • y, N.smul_mem _ hy, ?_⟩
      rw [hT_smul, RingEquiv.apply_symm_apply]
  obtain ⟨s', hs', hmem⟩ := h (Submodule.subset_span ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hyeq⟩ := hspan _ hmem
  have hinj : Function.Injective (fun (x : Fin m → K) (i : Fin m) => iE (x i)) := by
    intro a b hab
    funext i
    exact iE.injective (congrFun hab i)
  have hsx : σ.symm s' • x = y := by
    apply hinj
    show (fun i => iE ((σ.symm s' • x) i)) = fun i => iE (y i)
    rw [hT_smul, RingEquiv.apply_symm_apply]
    exact hyeq
  show ∃ s ∈ P.asIdeal.primeCompl, s • x ∈ N
  refine ⟨σ.symm s', ?_, ?_⟩
  · intro hcon
    exact hs' hcon
  · rw [hsx]
    exact hy
