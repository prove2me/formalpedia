-- Prove2me | Theorems.hex_37.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__eq_zero_of_embedding_mem_isotropic_0ba084809da3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__eq_zero_of_embedding_mem_isotropic_0ba084809da3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:28.690055+00:00
-- url     : https://prove2.me/theorems/376a490c-1f09-48bc-9f4d-e44985b4276f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  eq zero of embedding mem isotropic 0ba084809da3: P2 M Formalism Main Notions Bridge Lemma  eq zero of embedding mem isotropic 0ba084809da3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  eq zero of embedding mem isotropic 0ba084809da3 construction uses the P2 M Formalism Main Notions Bridge Lemma  eq zero of embedding mem isotropic 0ba084809da3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L50-L62

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include he

theorem P2M_Formalism_MainNotions_BridgeLemma__eq_zero_of_embedding_mem_isotropic_0ba084809da3 {x : (D.sp.X 0).V} (hx : D.sp.iXY 0 x ∈ Xsp (lf D F0)) : x = 0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«eq_zero_of_embedding_mem_isotropic» := P2M_Formalism_MainNotions_BridgeLemma__eq_zero_of_embedding_mem_isotropic_0ba084809da3
