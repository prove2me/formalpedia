-- Prove2me | Theorems.hex_3d.hex_0e.Thm_P2M_ModelDimension_evR_eq_of_sec__eq_1fd7a14c8577
-- name    : P2M_ModelDimension_evR_eq_of_sec__eq_1fd7a14c8577
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:08.845842+00:00
-- url     : https://prove2.me/theorems/3d0e7a20-b66c-56dc-90d7-1f42e583986f
-- title:
--   P2 M Model Dimension ev R eq of sec  eq 1fd7a14c8577: P2 M Model Dimension ev R eq of sec  eq 1fd7a14c8577
-- statement:
--   The P2 M Model Dimension ev R eq of sec  eq 1fd7a14c8577 construction uses the P2 M Model Dimension ev R eq of sec  eq 1fd7a14c8577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CuspFormExtensionVanishing.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CuspFormExtensionVanishing.lean#L16-L35

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_50.hex_1f.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CuspFormExtensionVanishing
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open ModelDimension
open GlobalTheory.FlatLine GlobalTheory.CompHS

theorem P2M_ModelDimension_evR_eq_of_sec__eq_1fd7a14c8577 {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
    {Y : Model Xo c (RingHom.id c.F)} (X : GlobalTheory.FlagMod.FlagCover Y) (Z : Comp Xo c) {e : Ix Dw → ℤ}
    (f g : secZ Xo c e) (h : sec₀ X Z e f = sec₀ X Z e g) {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) (hy : LiesOn Z y) : evR Xo c f.1 y = evR Xo c g.1 y := by sorry

alias «ModelDimension».«evR_eq_of_sec₀_eq» := P2M_ModelDimension_evR_eq_of_sec__eq_1fd7a14c8577
