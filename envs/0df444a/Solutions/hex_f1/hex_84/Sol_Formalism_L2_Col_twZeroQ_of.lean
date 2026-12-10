-- Prove2me | solution 1 for Formalism.L2.Col.twZeroQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:07:18.788977+00:00
-- url     : https://prove2.me/submissions/83fdc17e-0452-4a50-8d38-dc2eb85b2080

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_84.hex_80.Thm_Formalism_L2_Col_twZr_grp
import Theorems.hex_94.hex_e4.Thm_Formalism_L2_Col_twZr_chr
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (hc : cst.Ok) : TwZeroQ Ch sel mu cst := fun P hP =>
  ⟨twZr_grp hP cst.sharp, fun r hr => twZr_chr hc P hP r hr⟩
end Formalism.L2.Col
