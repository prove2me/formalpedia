-- Prove2me | solution 1 for GlobalTheory.ExportSeries.Base.mem_latAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:21:11.117275+00:00
-- url     : https://prove2.me/submissions/a21b16e8-b767-44e5-90f6-e0ab6292ac77

import Mathlib
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_74.Thm_Formalism_L2_DIV_stabilizer_eq_stabilizer_lattice
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_bb.hex_5e.Thm_Formalism_UG_P_csEquiv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.Base
variable (B : Base S T)
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (emb : D.what₂.Tau → (D.host.E →+* K)) (O : Subring ℂ)
variable {B σ emb O}
namespace GlobalTheory.ExportSeries.Base
theorem _root_.solution (hF : B.F.Good) {γ : GQ S} {γE : GL (Fin S.rank) D.host.E} (hγ : Bridge.IsRatMat S γ γE)
    (h k : Bridge.Gf S) (hk : Formalism.UG.bc (Lev.swapAE D) k.1 ∈ St B.F.βS) (x : Fin S.rank → D.host.E) :
    x ∈ B.latAt (Bridge.ratF S γ * h * k) ↔ (γE⁻¹).val *ᵥ x ∈ B.latAt h := by
  rw [stabilizer_eq_stabilizer_lattice _ _ _ _ _ hF.frS] at hk
  have e : Formalism.UG.bc (Lev.swapAE D) (Bridge.ratF S γ).1 =
      Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γE := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    change Lev.swapAE D (finPart D ((matHom S γ).val i j)) = _
    rw [show matHom S γ = _ from hγ]
    rfl
  have e2 : Formalism.UG.bc (Lev.swapAE D) (Bridge.ratF S γ * h * k).1 =
      Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γE *
        Formalism.UG.bc (Lev.swapAE D) h.1 * Formalism.UG.bc (Lev.swapAE D) k.1 := by
    rw [← e, ← MonoidHom.map_mul, ← MonoidHom.map_mul]
    rfl
  unfold latAt
  rw [e2]
  exact Formalism.UG.P.csEquiv_mem _ γE _ _ hk x
end GlobalTheory.ExportSeries.Base
