-- Prove2me | solution 2 for GlobalTheory.DoubledPlaneEmb.conj_conj_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:11:45.032304+00:00
-- url     : https://prove2.me/submissions/22c20199-e630-4d4f-a141-8ec68e4c1ca2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (a : E) : σ (σ a) = a := by
  first
  | exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h a)
  | (intros; exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h a))
  | (apply PositivityTheory.ThKG.Tow.Pln.sigma_sigma <;> first | assumption | infer_instance)
