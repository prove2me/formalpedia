-- Prove2me | Theorems.hex_1f.hex_f3.Thm_Formalism_L2_SG_Pf_LocUnramP_coords_mem
-- name    : Formalism.L2.SG.Pf.LocUnramP.coords_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:46:04.988902+00:00
-- url     : https://prove2.me/theorems/1ff391e3-c318-5552-a555-6b658781387a
-- title:
--   Loc Unram P: coords mem
-- statement:
--   The Loc Unram P construction uses the coords mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L308-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L308-L351

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)

theorem Formalism.L2.SG.Pf.LocUnramP.coords_mem (θ : D.host.E) (c tr nm : 𝓞 D.host.F) (hθ : IsIntegral ℤ θ)
    (hc : ((c : D.host.F) : D.host.E) = (θ - D.conjF θ) ^ 2) (hcp : c ∉ p.asIdeal)
    (htr : ((tr : D.host.F) : D.host.E) = θ + D.conjF θ) (hnm : ((nm : D.host.F) : D.host.E) = θ * D.conjF θ)
    (y : (D.s.atP p).Ep) (hy : y ∈ (D.s.atP p).O) (a b : (D.s.atP p).Fp)
    (hab : y = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a +
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b * (D.s.atP p).ιE θ) :
    a ∈ 𝒪[(D.s.atP p).Fp] ∧ b ∈ 𝒪[(D.s.atP p).Fp] := by sorry
