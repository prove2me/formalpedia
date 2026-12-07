-- Prove2me | solution 1 for GlobalTheory.MidLineParam.rat_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:10.53199+00:00
-- url     : https://prove2.me/submissions/9737ac41-f493-4a88-b1be-6ea1f2dadd64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
import Definitions.hex_0d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLift
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_3d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatUOfForm
import Theorems.hex_a4.hex_e5.Thm_GlobalTheory_MidLineParam_incM_mulVec
import Theorems.hex_ee.hex_87.Thm_GlobalTheory_MidLineParam_rat_mat
import Theorems.hex_8e.hex_0b.Thm_GlobalTheory_MidLineParam_form_mulVec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.MidLineParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.MidLineParam
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g : UA σ J} (hg : g ∈ ratU σ J) :
    ∃ Q : Matrix (Fin n) (Fin n) E, (∀ v, mat g *ᵥ incV F v = incV F (Q *ᵥ v)) ∧
      ∀ a b, form σ J (Q *ᵥ a) (Q *ᵥ b) = form σ J a b := by
  obtain ⟨Q, hm, hQ⟩ := rat_mat hg
  exact ⟨Q, fun v => by rw [hm, incM_mulVec], form_mulVec hQ⟩
end GlobalTheory.MidLineParam
