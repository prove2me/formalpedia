-- Prove2me | Theorems.hex_32.hex_a1.Thm_Formalism_IndefR_Bridge_ClassPres_eq_zero_of_wsum
-- name    : Formalism.IndefR.Bridge.ClassPres.eq_zero_of_wsum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:54.199165+00:00
-- url     : https://prove2.me/theorems/32a1132a-a2eb-5b4b-9b7b-edd3bc40fb94
-- title:
--   Class Pres: eq zero of wsum
-- statement:
--   The Class Pres construction uses the eq zero of wsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L149-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L149-L161

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)

theorem Formalism.IndefR.Bridge.ClassPres.eq_zero_of_wsum {w : S.Cl → W}
    (h : ∑ c, ((S.wt c : ℂ))⁻¹ * inner ℂ (w c) (w c) = 0) (c : S.Cl) : w c = 0 := by sorry
