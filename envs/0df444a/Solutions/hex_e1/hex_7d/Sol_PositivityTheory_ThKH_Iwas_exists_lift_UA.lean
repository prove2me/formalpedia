-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.exists_lift_UA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:17.941895+00:00
-- url     : https://prove2.me/submissions/1934d913-f0b8-4c88-8597-09d94c0c8158

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0f.hex_af.Thm_PositivityTheory_ThKH_Iwas_at_add
import Theorems.hex_e4.hex_2e.Thm_PositivityTheory_ThKH_Iwas_at_map
import Theorems.hex_56.hex_5e.Thm_PositivityTheory_ThKH_Iwas_at_mul_left
import Theorems.hex_6f.hex_d1.Thm_PositivityTheory_ThKH_Iwas_at_mul_right
import Theorems.hex_1c.hex_4d.Thm_PositivityTheory_ThKH_Iwas_at_transpose
import Theorems.hex_6d.hex_f4.Thm_PositivityTheory_ThKH_Iwas_map_gram
import Theorems.hex_93.hex_74.Thm_PositivityTheory_ThKH_Iwas_mat_inj
import Theorems.hex_91.hex_5b.Thm_PositivityTheory_ThKH_Iwas_mat_surj
import Theorems.hex_1a.hex_dd.Thm_PositivityTheory_ThKH_Iwas_piE_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
open GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (hw : IsInertAt F E v w) {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
    (hc : IsConjAt σ h c) (W : Spc F E n) {g g' : Matrix (Fin n) (Fin n) (w.adicCompletion E)} (hg : g * g' = 1)
    (hi : Iso c (W.J.map (algebraMap E _)) (W.J.map (algebraMap E _)) g) :
    ∃ k ∈ UAt σ W (evFin F v), (mat k).map (piE h) = g := by
  obtain ⟨X, hX, eX⟩ := mat_surj h (g - 1)
  obtain ⟨X', hX', eX'⟩ := mat_surj h (g' - 1)
  have one : (1 : Matrix (Fin n) (Fin n) (AE F E)).map (piE h) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have e1 : (1 + X).map (piE h) = g := by rw [Matrix.map_add _ (map_add _), one, eX, add_sub_cancel]
  have e2 : (1 + X').map (piE h) = g' := by rw [Matrix.map_add _ (map_add _), one, eX', add_sub_cancel]
  have e3 : (1 + X) * (1 + X') = 1 := mat_inj hw h (by
    rw [show (1 + X) * (1 + X') - 1 = X * (1 + X') + X' by noncomm_ring]
    exact at_add (at_mul_left hX _) hX') (by rw [Matrix.map_mul, e1, e2, hg, one])
  refine ⟨⟨⟨1 + X, 1 + X', e3, mul_eq_one_comm.1 e3⟩, ?_⟩, ?_, e1⟩
  · change (1 + X)ᵀ * incM F W.J * (1 + X).map (cA σ) = incM F W.J
    refine mat_inj hw h ?_ ?_
    · have a1 : (1 + X).map (cA σ) = 1 + X.map (cA σ) := by
        rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
      rw [show (1 + X)ᵀ * incM F W.J * (1 + X).map (cA σ) - incM F W.J =
          Xᵀ * (incM F W.J * (1 + X).map (cA σ)) + incM F W.J * X.map (cA σ) by
        rw [a1, Matrix.transpose_add, Matrix.transpose_one]; noncomm_ring]
      exact at_add (at_mul_left (at_transpose hX) _) (at_mul_right _ (at_map hX))
    · rw [map_gram hc, e1, hi]
      exact Matrix.ext fun i j => (piE_incl h _).symm
  · change At _ (1 + X - 1)
    rwa [add_sub_cancel_left]
end PositivityTheory.ThKH.Iwas
