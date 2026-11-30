-- Prove2me | Theorems.hex_1d.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inv_mem_intW_40c4132e7194
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inv_mem_intW_40c4132e7194
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:22.89765+00:00
-- url     : https://prove2.me/theorems/1d4eeec7-f18d-5cc8-b8c4-855384493106
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inv mem int W 40c4132e7194: P2 M Formalism Basic Notions Examples  NZ inv mem int W 40c4132e7194
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inv mem int W 40c4132e7194 construction uses the P2 M Formalism Basic Notions Examples  NZ inv mem int W 40c4132e7194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L118-L126

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {D : D7} (c : LatCmp D)
variable {c} (N : NuData c)

theorem P2M_Formalism_BasicNotions_Examples__NZ_inv_mem_intW_40c4132e7194 (w : D.what₂.places.Pl) (s : 𝓞 D.what₂.LL) (hs : s ∉ (D.plEq w).asIdeal) :
    (algebraMap (𝓞 D.what₂.LL) D.what₂.LL s)⁻¹ ∈ intW D.what₂.places w ∧ algebraMap (𝓞 D.what₂.LL) D.what₂.LL s ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inv_mem_intW» := P2M_Formalism_BasicNotions_Examples__NZ_inv_mem_intW_40c4132e7194
