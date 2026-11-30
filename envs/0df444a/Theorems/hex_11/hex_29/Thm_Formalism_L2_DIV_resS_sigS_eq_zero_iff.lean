-- Prove2me | Theorems.hex_11.hex_29.Thm_Formalism_L2_DIV_resS_sigS_eq_zero_iff
-- name    : Formalism.L2.DIV.resS_sigS_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:26:42.243233+00:00
-- url     : https://prove2.me/theorems/1129a49b-5fbb-5cd0-9250-5a60e0b641de
-- title:
--   DIV: res S sig S eq zero iff
-- statement:
--   The DIV construction uses the res S sig S eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroupLemmas.lean#L902-L909
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroupLemmas.lean#L902-L909

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.DIV.resS_sigS_eq_zero_iff (hc : CMData F E) {PP PP' : Pl E} (h : IsConjPl PP PP') (s : intAf F E) :
    resS F PP' (sigS hc s) = 0 ↔ resS F PP s = 0 := by sorry
