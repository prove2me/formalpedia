-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Asm.asmNormInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:54:07.769009+00:00
-- url     : https://prove2.me/submissions/3887db05-aae4-434b-be23-5cf1bb4ae45a

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Exp.Asm
theorem _root_.solution (ω : kˣ →* ℂˣ) (m s : ℝ) (hn : ∀ z, ‖(ω z : ℂ)‖ = nabs k z ^ (m * s)) :
    ∀ z, ‖((ω⁻¹ : kˣ →* ℂˣ) z : ℂ)‖ = nabs k z ^ (m * -s) := by
  intro z
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hn, ← Real.rpow_neg (nabs_pos' k z).le, mul_neg]
end PositivityTheory.RgUd.Exp.Asm
