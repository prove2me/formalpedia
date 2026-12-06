-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TC.GLev0.valued_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:48:17.054663+00:00
-- url     : https://prove2.me/submissions/ea385626-a236-4f03-a209-b4471380785d

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_f2.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_bc_conj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f3.hex_97.Thm_GlobalTheory_Mem_Col2_LevRead_bc_adAt_congr
import Theorems.hex_77.hex_66.Thm_GlobalTheory_Mem_Col2_LevRead_entry_mem
import Theorems.hex_95.hex_39.Thm_GlobalTheory_Mem_Col2_LevRead_valued_adAt_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (S : StepLevel F E σ J T f bad) {w : HeightOneSpectrum (𝓞 E)} (hw : w.under (𝓞 F) = v)
    (hL : ∀ y, y ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb ↔ ∀ b, y b ∈ intV E v)
    {k z : GL (Fin n) (AfE F E)} (hk : bc (prV (E := E) v) k = 1) (hz : z ∈ S.U) (a b : Fin n) :
    Valued.v (adAt F w ((k⁻¹ * z * k).1 a b)) ≤ 1 := by
  rw [bc_adAt_congr hw (bc_conj hk z)]
  exact valued_adAt_le hw (entry_mem hL (S.Uloc_lev _ (((S.U_eq z).1 hz).2 _)) a b)
end GlobalTheory.Mem.Col2.TC.GLev0
