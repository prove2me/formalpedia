-- Prove2me | solution 2 for GlobalTheory.ThK.TorusCentre.incM_cA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:57:22.522734+00:00
-- url     : https://prove2.me/submissions/86ab7e2e-dc4c-40a1-b46e-cc5e583a2773

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_11.hex_f9.Thm_GlobalTheory_LeviUnitary_incM_conj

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) : (incM F A).map (cA σ).toRingHom = incM F (A.map σ) := by
  first
  | exact (GlobalTheory.LeviUnitary.incM_conj A)
  | (intros; exact (GlobalTheory.LeviUnitary.incM_conj A))
  | (apply GlobalTheory.LeviUnitary.incM_conj <;> first | assumption | infer_instance)
