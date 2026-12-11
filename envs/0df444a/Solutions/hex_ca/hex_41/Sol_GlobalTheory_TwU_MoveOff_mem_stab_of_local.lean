-- Prove2me | solution 1 for GlobalTheory.TwU.MoveOff.mem_stab_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:29:39.815389+00:00
-- url     : https://prove2.me/submissions/722b102e-6845-4b34-8630-1668b9ff797f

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
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_LatticeStabLocal_mem_stabGL_adele_iff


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
theorem _root_.solution {n : ℕ} (N : Submodule (𝓞 E) (Fin n → E)) [Module.Finite (𝓞 E) N]
    (g h : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hg : g ∈ stabGL (latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) N))
    (hh : ∀ v, bc (prV (E := E) v) h = bc (prV (E := E) v) g ∨ bc (prV (E := E) v) h = 1) :
    h ∈ stabGL (latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) N) := by
  rw [GlobalTheory.LatticeStabLocal.mem_stabGL_adele_iff] at hg ⊢
  intro v
  rcases hh v with e | e <;> rw [e]
  · exact hg v
  · exact one_mem _
end GlobalTheory.TwU.MoveOff
