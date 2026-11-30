-- Prove2me | Theorems.hex_39.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_coeff_aeval_scale_856f22d3a4d1
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_coeff_aeval_scale_856f22d3a4d1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:12:04.505465+00:00
-- url     : https://prove2.me/theorems/39b8b494-11bc-40f7-af69-f5e13ed26ca6
-- title:
--   P2 M Formalism Basic Notions Examples  NZ coeff aeval scale 856f22d3a4d1: P2 M Formalism Basic Notions Examples  NZ coeff aeval scale 856f22d3a4d1
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ coeff aeval scale 856f22d3a4d1 construction uses the P2 M Formalism Basic Notions Examples  NZ coeff aeval scale 856f22d3a4d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevE.lean#L15-L28

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
variable {σ K : Type*} [Field K]

theorem P2M_Formalism_BasicNotions_Examples__NZ_coeff_aeval_scale_856f22d3a4d1 (c : σ → K) (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (aeval (fun x => C (c x) * X x) f) = (m.prod fun x n => c x ^ n) * coeff m f := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«coeff_aeval_scale» := P2M_Formalism_BasicNotions_Examples__NZ_coeff_aeval_scale_856f22d3a4d1
