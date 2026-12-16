-- Prove2me | Theorems.hex_3a.hex_6b.Thm_Formalism_L2_Col_DetChrChi_chiReads_of_rel
-- name    : Formalism.L2.Col.DetChrChi.chiReads_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:06:58.240672+00:00
-- url     : https://prove2.me/theorems/3a6bcd1f-51ac-57b4-9b2a-c380ecd3bd9c
-- title:
--   Det Chr Chi: chi Reads of rel
-- statement:
--   The Det Chr Chi construction uses the chi Reads of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrChi.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrChi.lean#L98-L103

import Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
import Definitions.hex_e9.hex_48.Def_Formalism_LocalToGlobal_Columns_Target
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_bf.hex_a3.Def_Formalism_LocalToGlobal_Columns_DetChrChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrChi
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)

theorem Formalism.L2.Col.DetChrChi.chiReads_of_rel (D : D7) {σ₀ : X.K →+* ℂ} (K : KerAmbTied D X σ₀) (Dc : DetChr X R.m) (hc : CMData X.F X.E) (u : Pr.Word)
    (h : RelReads W Λ D K Dc hc u) : ChiReads W Λ D K Dc hc u := by sorry
