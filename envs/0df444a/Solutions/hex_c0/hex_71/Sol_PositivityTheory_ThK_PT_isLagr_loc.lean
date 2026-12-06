-- Prove2me | solution 1 for PositivityTheory.ThK.PT.isLagr_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:11.883101+00:00
-- url     : https://prove2.me/submissions/cec00769-ca2b-4bca-967e-777c25ba7d3b

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol
import Theorems.hex_7b.hex_cd.Thm_PositivityTheory_ThK_PT_comp_cA
import Theorems.hex_c5.hex_2c.Thm_PositivityTheory_ThK_PT_comp_incl
import Theorems.hex_d6.hex_e0.Thm_PositivityTheory_ThK_PT_isField_Ev
import Theorems.hex_a2.hex_ef.Thm_PositivityTheory_ThK_PT_isLagr_of_free
import Theorems.hex_0e.hex_31.Thm_PositivityTheory_ThK_PT_isQuad_Ev
import Theorems.hex_b0.hex_00.Thm_PositivityTheory_ThK_PT_isSkew_loc
import Theorems.hex_c6.hex_07.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_left
import Theorems.hex_70.hex_63.Thm_PositivityTheory_ThKH_Iwas_at_sgE
import Theorems.hex_32.hex_e9.Thm_PositivityTheory_ThKH_Iwas_comp_sgE
import Theorems.hex_a7.hex_74.Thm_PositivityTheory_ThKH_Iwas_eq_zero_of_at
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
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
theorem solution [Invertible (2 : Fv F v)] {B : Base F E} (hσ : IsCMExt F E σ) (hw : IsInertAt F E v w) {W : Spc F E d} {r s : ℕ}
    (hW : W.IsSkew σ B r s) {m : ℕ} {Cy : Matrix (Fin d) (Fin m) (AE F E)} (hL : IsLagAt σ W v Cy) :
    IsLagr (cV σ v) (locM W.J v) (Cy.map (compFin F E v)) := by
  obtain ⟨ξ, hξ⟩ := isQuad_Ev hσ v
  refine isLagr_of_free (isField_Ev hw) hξ.invol hL.rank (isSkew_loc hW) ?_ fun t ht => ?_
  · have := congrArg (fun M => M.map (compFin F E v)) hL.iso
    simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at this
    have e1 : (incM F W.J).map (compFin F E v) = locM W.J v := Matrix.ext fun i j => comp_incl (F := F) (v := v) (W.J i j)
    have e2 : (Cy.map (cA σ)).map (compFin F E v) = (Cy.map (compFin F E v)).map (cV σ v) :=
      Matrix.ext fun i j => comp_cA (σ := σ) (v := v) (Cy i j)
    rwa [e1, e2, Matrix.transpose_map] at this
  · let t' : Fin m → AE F E := fun i => ThKH.Iwas.sgE E v (t i)
    have e : compFin F E v ∘ t' = t := funext fun i => ThKH.Iwas.comp_sgE _
    have ht' : At (evFin F v) t' := fun u hu => funext fun i => ThKH.Iwas.at_sgE _ u hu
    have := hL.free t' ht' (funext fun i => ThKH.Iwas.eq_zero_of_at
      (fun u hu => congrFun (ThKH.Iwas.at_mulVec_left hL.supp t' u hu) i) (by
        rw [RingHom.map_mulVec, e, ht]; rfl))
    rw [← e, this]
    exact funext fun i => map_zero _
