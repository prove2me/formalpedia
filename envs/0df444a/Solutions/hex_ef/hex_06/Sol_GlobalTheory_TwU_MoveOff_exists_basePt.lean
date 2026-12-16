-- Prove2me | solution 1 for GlobalTheory.TwU.MoveOff.exists_basePt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:37.362305+00:00
-- url     : https://prove2.me/submissions/de6720e7-fbcc-4179-b9c9-5d12c44676f4

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelTwistTrivialLocalMove
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_f9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsReadingStepMoveBasePointsOneOffLevelPrime
import Theorems.hex_54.hex_de.Thm_GlobalTheory_TwU_MoveOff_exists_one_on
import Theorems.hex_9a.hex_5a.Thm_GlobalTheory_TwU_MoveOff_finite_over
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.MoveOff
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwU.MoveOff
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
    (S : Formalism.L2.Forms.StepLevel F E σ J T f bad) (hT : T ≠ 0) (k : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hkU : k ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hkV : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∉ v.asIdeal → bc (prV (E := E) v) k ∈ levelVL σ J v S.Lb) :
    ∃ k' : GlobalTheory.TwU.basePts S, ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∉ v.asIdeal →
      bc (prV (E := E) v) k'.1 = bc (prV (E := E) v) k := by
  have hS := finite_over (F := F) hT
  obtain ⟨g, hg, h1, h2⟩ := exists_one_on σ J hS.toFinset k hkU
  refine ⟨⟨g, (GlobalTheory.TwU.mem_basePts_iff S g).2 ⟨hg, fun v => ?_, fun v hv => h1 v (hS.mem_toFinset.2 hv)⟩⟩,
    fun v hv => h2 v fun h => hv (hS.mem_toFinset.1 h)⟩
  by_cases hv : (T : 𝓞 F) ∈ v.asIdeal
  · rw [h1 v (hS.mem_toFinset.2 hv)]
    exact one_mem _
  · rw [h2 v fun h => hv (hS.mem_toFinset.1 h)]
    exact hkV v hv
end GlobalTheory.TwU.MoveOff
