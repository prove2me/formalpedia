-- Prove2me | Theorems.hex_0c.hex_be.Thm_P2M_Formalism_MainNotions_BridgeLemma__inner_decomp_orth_range_721a655f3edd
-- name    : P2M_Formalism_MainNotions_BridgeLemma__inner_decomp_orth_range_721a655f3edd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:59.979463+00:00
-- url     : https://prove2.me/theorems/0cbe658a-e3b5-51b2-b3f0-aa1aec261dc2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  inner decomp orth range 721a655f3edd: P2 M Formalism Main Notions Bridge Lemma  inner decomp orth range 721a655f3edd
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  inner decomp orth range 721a655f3edd construction uses the P2 M Formalism Main Notions Bridge Lemma  inner decomp orth range 721a655f3edd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExtendByIdentitySymmFixOrth.lean#L126-L133

import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__inner_decomp_orth_range_721a655f3edd (w w' : (D.sp.X 0).V) (b b' : (VS D).V)
    (hb : b ∈ orth (hS D) (LinearMap.range (D.sp.iXY 0))) (hb' : b' ∈ orth (hS D) (LinearMap.range (D.sp.iXY 0))) :
    (VS D).hT (D.sp.iXY 0 w + b) (D.sp.iXY 0 w' + b') = (D.sp.X 0).hT w w' + (VS D).hT b b' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«inner_decomp_orth_range» := P2M_Formalism_MainNotions_BridgeLemma__inner_decomp_orth_range_721a655f3edd
