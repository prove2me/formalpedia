-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_chrOk_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:00:05.284592+00:00
-- url     : https://prove2.me/submissions/cef690fc-a27b-4082-be74-5dace20868e5

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_6b.hex_96.Thm_Formalism_L2_Col_clXQ_tgtEv
import Theorems.hex_5e.hex_61.Thm_Formalism_L2_Col_clXQ_chrOk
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (hCT : TruncatedUnfoldingChangeOfVarsTarget) (hc : cst.Ok) {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hd : TwDegOne X w.1) (hi : i + 2 ≤ R.m)
    (hD : i + 1 ≤ cst.D w) {hal : AutY X R i} {h : AutY X R (i + 1)} (hba : TwBdd (Pr := Pr) i w.1 hal)
    (hbb : TwBdd (Pr := Pr) (i + 1) w.1 h) (hint : prCat (Pr := Pr) cst.sharp (i + 1) w.1 h ≤ GLint X.E (R.N (i + 1)) w.1)
    (hne : FiniteSumNonzeroLargeDepth Ch sel mu cst i w hal h) : TwChrOk Ch sel mu cst (i + 1) w h :=
  clXQ_chrOk hint (clXQ_tgtEv hCT hc hw hd hi hD hba hbb) hne
end Formalism.L2.Col
