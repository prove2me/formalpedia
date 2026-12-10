-- Prove2me | solution 1 for Formalism.L2.Col.localizationAt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T00:59:56.907208+00:00
-- url     : https://prove2.me/submissions/a9db208a-51f5-40bd-ac80-9ae418db240a

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
omit [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (I : Ideal (𝓞 E)) [I.IsPrime] {A B : Submodule (𝓞 E) (Fin n → E)} (e : A = B) : localization₂ I A = localization₂ I B := by
  rw [e]
end Formalism.L2.Col
