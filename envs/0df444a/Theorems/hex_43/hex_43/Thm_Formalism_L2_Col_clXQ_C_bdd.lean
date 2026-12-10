-- Prove2me | Theorems.hex_43.hex_43.Thm_Formalism_L2_Col_clXQ_C_bdd
-- name    : Formalism.L2.Col.clXQ_C_bdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:42:06.032649+00:00
-- url     : https://prove2.me/theorems/4343a8e1-4615-52e9-b5a4-22abc2ebfc74
-- title:
--   Col: cl XQ C bdd
-- statement:
--   The Col construction uses the cl XQ C bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L130-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/UnfoldingPhiCompLeftUnipotentSource.lean#L130-L141

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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

theorem Formalism.L2.Col.clXQ_C_bdd {j : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) {h r : AutY X R j} (hb : TwBdd (Pr := Pr) j w.1 h)
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j w.1) h) (v : Sp X.E (R.N j + cOf R j)) (hv : ∀ l, IntAt w.1 (v l))
    (l : Fin (R.N j + cOf R j)) : IntAt w.1 ((qOf w.1 : X.E) ^ j * r v l) := by sorry
