-- Prove2me | solution 1 for Formalism.L2.Col.vdil_dia_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:02.86561+00:00
-- url     : https://prove2.me/submissions/8b0a7f6d-28a7-454a-8717-23ef1c02ab5d

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_2c.hex_f0.Thm_Formalism_L2_Col_DecoSet_dia_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) {π : 𝓞 E} (h : BasePi ST π)
  (v : HeightOneSpectrum (𝓞 F))
variable (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (c c' : DiaG E ST) (d : DecoSet E n ST SG) : (d.dia c).dia c' = (d.dia c').dia c := by
  rw [← DecoSet.dia_mul, ← DecoSet.dia_mul, mul_comm]
end Formalism.L2.Col
