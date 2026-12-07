-- Prove2me | solution 1 for GlobalTheory.ArchSchB.sub_at_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:38:26.547079+00:00
-- url     : https://prove2.me/submissions/2e58f804-a91e-4ef6-8d05-4d355dae5adc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_d6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
open GlobalTheory GlobalTheory.ArchSchB
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ArchSchB
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (AF F) M] {x : M} (c : AF F) (hx : At (evI F) x) :
    At (evI F) (c • x) :=
  fun u hu => by rw [smul_comm, hx u hu, smul_zero]
end GlobalTheory.ArchSchB
