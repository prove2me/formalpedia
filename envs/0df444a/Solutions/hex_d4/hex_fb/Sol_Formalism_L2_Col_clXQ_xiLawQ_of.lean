-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_xiLawQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:00:17.464383+00:00
-- url     : https://prove2.me/submissions/fd5a2841-7725-4c07-8194-99f57f0cc94a

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_6b.hex_96.Thm_Formalism_L2_Col_clXQ_tgtEv
import Theorems.hex_bb.hex_d8.Thm_Formalism_L2_Col_clXQ_srcEv
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_56.hex_6a.Thm_Formalism_L2_Col_clXQ_xiLawQ_ev
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
theorem _root_.solution {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} (hCT : TruncatedUnfoldingChangeOfVarsTarget) (hCS : TruncatedUnfoldingChangeOfVarsSource)
    (hok : L.Ok Ch sel mu cst G m2) (hd : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → TwDegOne X w.1)
    (hb : ∀ j (b : L.β j) (w : rowSG Pr sel mu), w.1 ∉ Pr.vGs → TwBdd (Pr := Pr) j w.1 (L.h j b w))
    (hD : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → m2 ≤ cst.D w) {i : ℕ} (hi : i < m2) (al : L.β i) (be : L.β (i + 1)) :
    XiLawQ Ch sel mu cst L i al be :=
  clXQ_xiLawQ_ev hok hi al be
    (fun w hw => clXQ_tgtEv hCT hok.cst_ok hw (hd w hw) (by have := hok.hm; omega) (by have := hD w hw; omega) (hb i al w hw)
      (hb (i + 1) be w hw))
    (fun w hw => clXQ_srcEv hCS hok.cst_ok hw (hd w hw) (by have := hok.hm; omega) (by have := hD w hw; omega) (hb i al w hw)
      (hb (i + 1) be w hw))
end Formalism.L2.Col
