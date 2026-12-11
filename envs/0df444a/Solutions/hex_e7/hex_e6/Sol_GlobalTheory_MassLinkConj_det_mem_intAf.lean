-- Prove2me | solution 1 for GlobalTheory.MassLinkConj.det_mem_intAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:01:55.319084+00:00
-- url     : https://prove2.me/submissions/89ab2265-2939-4b92-944d-c112386615d6

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_19.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryPartIsInvertibleUnitaryAdelic
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_e1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLatticeStatement
import Definitions.hex_93.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalenceStatement
import Definitions.hex_e0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRepresentativesThetaCompatible
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLinkConj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain
open scoped Matrix
namespace GlobalTheory.MassLinkConj
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (hx : x ∈ Formalism.L2.DIV.St β) : x.1.det ∈ Formalism.L2.Herm.intAf F E := by
  obtain ⟨y, rfl⟩ := hx
  have e : (Formalism.L2.DIV.frGL β y).1.det = (Formalism.L2.DIV.intGL F E n y).1.det := by
    show (β * Formalism.L2.DIV.intGL F E n y * β⁻¹).1.det = _
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
      Units.inv_mul, Matrix.det_one, one_mul]
  rw [e]
  have e2 : (Formalism.L2.DIV.intGL F E n y).1 = (Formalism.L2.Herm.intAf F E).subtype.mapMatrix y.1 := rfl
  rw [e2, ← RingHom.map_det]
  exact (y.1.det).2
end GlobalTheory.MassLinkConj
