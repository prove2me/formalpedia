-- Prove2me | solution 1 for Formalism.L2.Col.clX_phiLaw_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:37:19.578721+00:00
-- url     : https://prove2.me/submissions/744c1737-ff8e-479e-af9e-43fb98861b15

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Theorems.hex_ce.hex_79.Thm_Formalism_L2_Col_clX_phiHyp
import Theorems.hex_e1.hex_c6.Thm_Formalism_L2_Col_clPf_phiGSLaw
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hB : OcbBase Ch sel mu cst m2) :
    ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → PhiGSLaw P.1 (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k R.rS R.r R.t (i + 1)
      (cOf R i) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) :=
  fun _ hi P hP => clPf_phiGSLaw (clX_phiHyp hB hi P hP) _ _
end Formalism.L2.Col
