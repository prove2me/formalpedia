-- Prove2me | solution 2 for GlobalTheory.WittIso.form_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:41:29.204952+00:00
-- url     : https://prove2.me/submissions/c6c52bf7-51d3-444e-a0ec-c4d7cc5acc6f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslation
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_SiegelNormalForm_form_single
import Theorems.hex_c2.hex_5c.Thm_PI_KEX_form_single
import Theorems.hex_93.hex_bd.Thm_PI_KoszulExact_form_single
import Theorems.hex_2b.hex_af.Thm_PositivityTheory_ThKG_Tow_Pln_form_single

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
open GlobalTheory GlobalTheory.WittIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
theorem _root_.solution (i j : Fin n) : form σ J (Pi.single i 1) (Pi.single j 1) = J i j := by
  first
  | exact (PositivityTheory.ThKG.Tow.Pln.form_single J i j)
  | (intros; exact (PositivityTheory.ThKG.Tow.Pln.form_single J i j))
  | (apply PositivityTheory.ThKG.Tow.Pln.form_single <;> first | assumption | infer_instance)
