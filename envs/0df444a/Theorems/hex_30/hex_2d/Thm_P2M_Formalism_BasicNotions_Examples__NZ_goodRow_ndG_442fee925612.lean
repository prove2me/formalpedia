-- Prove2me | Theorems.hex_30.hex_2d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_goodRow_ndG_442fee925612
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_goodRow_ndG_442fee925612
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:13.141851+00:00
-- url     : https://prove2.me/theorems/302da75e-4ce5-57e6-988e-7e22e9fdac28
-- title:
--   P2 M Formalism Basic Notions Examples  NZ good Row nd G 442fee925612: P2 M Formalism Basic Notions Examples  NZ good Row nd G 442fee925612
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ good Row nd G 442fee925612 construction uses the P2 M Formalism Basic Notions Examples  NZ good Row nd G 442fee925612 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L87-L87

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable {H} (Lb : Lbl H)
variable (H) (what₂ : Rows.Data R) (h : NHyp H what₂)

theorem P2M_Formalism_BasicNotions_Examples__NZ_goodRow_ndG_442fee925612 (σ : what₂.FT) : (ndG H Lb what₂ h).goodRow σ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«goodRow_ndG» := P2M_Formalism_BasicNotions_Examples__NZ_goodRow_ndG_442fee925612
