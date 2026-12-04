-- Prove2me | solution 1 for Formalism.L2.Col.ciLiftO_det_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:19:21.302357+00:00
-- url     : https://prove2.me/submissions/f1f52417-ea6c-4115-b933-713ae377379e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_55.hex_f1.Thm_Formalism_L2_Col_ciLiftO_red
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (M : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) : (ciLiftO P M.1).det ∉ P.asIdeal := by
  intro h
  have h1 : Ideal.Quotient.mk P.asIdeal (ciLiftO P M.1).det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [RingHom.map_det, ciLiftO_red] at h1
  exact (Matrix.isUnits_det_units M).ne_zero h1
end Formalism.L2.Col
