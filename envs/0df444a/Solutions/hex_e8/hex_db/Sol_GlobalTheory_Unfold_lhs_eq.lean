-- Prove2me | solution 1 for GlobalTheory.Unfold.lhs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:51.957199+00:00
-- url     : https://prove2.me/submissions/6fec4e2e-6b2c-4218-9011-b5e1cb4b7f8d

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_6f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqClosedSubgroupConjAverage
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumCompEqFinsumCardFiberMul
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldSumInvariantLeviConjStatement
import Definitions.hex_23.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetRelIndexInfConjConstStatement
import Definitions.hex_51.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexUnfoldSemidirectProductStatement
import Definitions.hex_92.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitCountParabolicUnfoldLeviStatement
import Definitions.hex_3d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSemidirectRepSurjectiveStatement
import Definitions.hex_c0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRelIndexNeZeroParabolicStatement
import Definitions.hex_32.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumFiberwiseOfFiniteSupportComplexStatement
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralSemidirectProductUnfolding
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f2.hex_d7.Thm_GlobalTheory_IwRed_avg_const
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.Unfold
namespace GlobalTheory.Unfold
theorem _root_.solution {P : Type} [Group P] [TopologicalSpace P] (KP : Subgroup P) (δ : P) (F : P → ℂ)
    (hF : ∀ k ∈ KP, ∀ x, F (k⁻¹ * x * k) = F x) :
    twOrb (MonoidHom.id P) KP δ F = ∑ᶠ d : DoubleCoset.Quotient (twCent (MonoidHom.id P) δ : Set P) (KP : Set P),
      (((twCent (MonoidHom.id P) δ ⊓ KP.map (MulAut.conj (Quotient.out d)).toMonoidHom).relIndex
        (cptPart (twCent (MonoidHom.id P) δ)) : ℕ) : ℂ) * F ((Quotient.out d)⁻¹ * δ * Quotient.out d) := by
  unfold twOrb
  refine finsum_congr fun d => ?_
  congr 1
  have h : (fun k : KP => F ((Quotient.out d * k)⁻¹ * δ * (MonoidHom.id P) (Quotient.out d * k))) =
      fun _ => F ((Quotient.out d)⁻¹ * δ * Quotient.out d) := by
    funext k
    rw [MonoidHom.id_apply, ← hF k k.2 ((Quotient.out d)⁻¹ * δ * Quotient.out d)]
    congr 1
    group
  rw [h, GlobalTheory.IwRed.avg_const]
end GlobalTheory.Unfold
