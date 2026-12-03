-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.iotaF_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:00.232103+00:00
-- url     : https://prove2.me/submissions/6199ad6f-7c10-4734-923b-b5e525baa3aa

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_16.hex_fe.Thm_Formalism_L2_SG_Pf_LocUnramP_iotaF_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
private theorem mem_integers_iff_valuation_le_one (z : (D.s.atP p).Fp) :
    z ∈ 𝒪[(D.s.atP p).Fp] ↔ ValuativeRel.valuation (D.s.atP p).Fp z ≤ 1 := by
  first
  | exact Valuation.mem_integer_iff _ _
  | exact Iff.rfl
private theorem valuative_le_iff_valuation_le (y z : (D.s.atP p).Fp) :
    y ≤ᵥ z ↔ ValuativeRel.valuation (D.s.atP p).Fp y ≤ ValuativeRel.valuation (D.s.atP p).Fp z :=
  Valuation.Compatible.vle_iff_le y z
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
section Om
variable (θ : D.host.E) (c tr nm : 𝓞 D.host.F)
end Om
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (x : 𝓞 D.host.F) (hx : x ∉ p.asIdeal) :
    ((D.s.atP p).ιF (x : D.host.F))⁻¹ ∈ 𝒪[(D.s.atP p).Fp] := by
  have h1 : ValuativeRel.valuation (D.s.atP p).Fp ((D.s.atP p).ιF (x : D.host.F)) ≤ 1 :=
    (mem_integers_iff_valuation_le_one p _).1 (iotaF_mem p x)
  have h2 : 1 ≤ ValuativeRel.valuation (D.s.atP p).Fp ((D.s.atP p).ιF (x : D.host.F)) := by
    rw [← (ValuativeRel.valuation (D.s.atP p).Fp).map_one, ← valuative_le_iff_valuation_le p, ← map_one (D.s.atP p).ιF,
      (D.s.atP p).val, map_one]
    refine not_lt.1 (fun h => hx ?_)
    first
    | exact (p.valuation_lt_one_iff_mem x).1 h
    | exact (p.valuation_lt_one_iff_mem (K := D.host.F) x).1 h
    | exact (p.valuation_lt_one_iff_mem D.host.F x).1 h
  rw [mem_integers_iff_valuation_le_one p, map_inv₀, le_antisymm h1 h2, inv_one]
end Formalism.L2.SG.Pf.LocUnramP
