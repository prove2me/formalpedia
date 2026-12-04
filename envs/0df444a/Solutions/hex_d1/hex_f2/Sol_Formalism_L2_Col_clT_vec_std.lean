-- Prove2me | solution 1 for Formalism.L2.Col.clT_vec_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:53:59.715219+00:00
-- url     : https://prove2.me/submissions/3304caba-4ccd-4129-b017-baedbb40f7ea

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_d0.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnfoldEquiv
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt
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
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {v : Sp E n}
    (h : ∀ l, l < n → IntAt P (Loc.atN v l)) : v ∈ stdAt E n P := by
  rw [ciMem_stdAt]
  intro i
  have := h i.1 i.2
  rwa [ocbS_atN_of_lt _ i.2] at this
end Formalism.L2.Col
