-- Prove2me | solution 2 for GlobalTheory.LeviK.sigma_invol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:07:11.881015+00:00
-- url     : https://prove2.me/submissions/aeeccb09-5288-487f-8477-08db016cd8be

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_fa.hex_57.Thm_PositivityTheory_ThKG_Tow_Pln_sigma_sigma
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (e : E) : σ (σ e) = e := by
  first
  | exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h e)
  | (intros; exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h e))
  | (apply PositivityTheory.ThKG.Tow.Pln.sigma_sigma <;> first | assumption | infer_instance)
