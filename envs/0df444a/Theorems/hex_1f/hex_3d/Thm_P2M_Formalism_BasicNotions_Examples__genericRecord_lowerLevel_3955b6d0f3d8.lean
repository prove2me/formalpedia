-- Prove2me | Theorems.hex_1f.hex_3d.Thm_P2M_Formalism_BasicNotions_Examples__genericRecord_lowerLevel_3955b6d0f3d8
-- name    : P2M_Formalism_BasicNotions_Examples__genericRecord_lowerLevel_3955b6d0f3d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:58:56.432493+00:00
-- url     : https://prove2.me/theorems/1f3d7f69-e8e0-51a0-be8d-3d1eb25e6ed3
-- title:
--   P2 M Formalism Basic Notions Examples  generic Record lower Level 3955b6d0f3d8: P2 M Formalism Basic Notions Examples  generic Record lower Level 3955b6d0f3d8
-- statement:
--   The P2 M Formalism Basic Notions Examples  generic Record lower Level 3955b6d0f3d8 construction uses the P2 M Formalism Basic Notions Examples  generic Record lower Level 3955b6d0f3d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GenericMemberLevelNearLower.lean#L544-L544
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GenericMemberLevelNearLower.lean#L544-L544

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_aa.hex_12.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GenericMemberLevelNearLower
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.MainNotions.Inhab
open scoped TensorProduct
variable {s : ℕ}
variable (H : Host (Rt s))
variable (hc : HCParam (Rt s))
  (hgap : ∀ (l : ℕ) (h : l + 1 < (Rt s).k - 1), hc.v ⟨l, by omega⟩ - hc.v ⟨l + 1, h⟩ = 4 * 1)
  (hlet : ∀ (l : ℕ) (h : l < (Rt s).k - 2), hc.u ⟨l + 1, by omega⟩ = hc.v ⟨l, by omega⟩ - 1 / 2)
variable (T : ℕ) [hT : Fact T.Prime] (Ts : ℝ) (hTs : 0 < Ts) (Gam : ℝ) (hG : 1 < Gam)
  (hw1 : Ts ≤ T) (hw2 : (T : ℝ) ≤ (1 + 1 / 64) * Ts)
  (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) (ht : THyp H)
  (hlev : T ∈ H.levelPrimes) (hpde : T ≠ H.pde ∧ T ≠ H.pde')
  (pz : 𝓞 H.E) (hK : (pz : H.E) ∈ H.K) (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
  (hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)})
  (G : LocalGap H)

theorem P2M_Formalism_BasicNotions_Examples__genericRecord_lowerLevel_3955b6d0f3d8 (u) : ((genericRecord H hc hgap hlet T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G).mem u).A.Tstar = Ts := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«genericRecord_lowerLevel» := P2M_Formalism_BasicNotions_Examples__genericRecord_lowerLevel_3955b6d0f3d8
