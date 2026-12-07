-- Prove2me | solution 2 for GlobalTheory.StabHaar.exists_haar_idele
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:29:16.398895+00:00
-- url     : https://prove2.me/submissions/49aa8456-66ef-4a55-bcf3-0c85de94fb94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Theorems.hex_dd.hex_fa.Thm_PositivityTheory_ThKG_Tow_Stab_exists_haar_idele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StabHaar
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution : ∃ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure := by
  first
  | exact PositivityTheory.ThKG.Tow.Stab.exists_haar_idele
  | (intros; exact PositivityTheory.ThKG.Tow.Stab.exists_haar_idele)
  | (apply PositivityTheory.ThKG.Tow.Stab.exists_haar_idele <;> first | assumption | infer_instance)
