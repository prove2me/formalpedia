-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.uInt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:51:41.108992+00:00
-- url     : https://prove2.me/submissions/a4da4247-2915-4b24-af75-968426492621

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_ea.hex_51.Thm_Formalism_L2_SG_Pf_PCount_natPrime_notMem
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_83.hex_c6.Thm_Formalism_L2_SG_Pf_LocModel_LM_inv_intCast_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution : UInt D := by
  intro p
  have h0 := D.host.g_prime 0
  have h1 := D.host.g_prime 1
  have hne := D.host.g_ne
  have h0q : ((D.host.g 0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h0.ne_zero
  have h1q : ((D.host.g 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h1.ne_zero
  have key : ∀ n : ℤ, (n : 𝓞 D.host.F) ∉ p.asIdeal →
      (D.s.atP p).ιF ((((n : ℚ))⁻¹ : ℚ) : D.host.F) ∈ 𝒪[(D.s.atP p).Fp] := by
    intro n hn
    rw [Rat.cast_inv, map_inv₀, Rat.cast_intCast]
    exact LocModel.LM.inv_intCast_mem p n hn
  unfold uP gpart Lat.gS
  split_ifs with ha hb
  · have e : (((D.host.g 0 : ℕ) : ℚ)) / (((D.host.g 0 * D.host.g 1 : ℕ)) : ℚ) =
        ((((D.host.g 1 : ℕ) : ℤ) : ℚ))⁻¹ := by
      push_cast; field_simp
    rw [e]
    exact key _ (natPrime_notMem p h1 (by rw [ha]; exact Ne.symm hne))
  · have e : (((D.host.g 1 : ℕ) : ℚ)) / (((D.host.g 0 * D.host.g 1 : ℕ)) : ℚ) =
        ((((D.host.g 0 : ℕ) : ℤ) : ℚ))⁻¹ := by
      push_cast; field_simp
    rw [e]
    exact key _ (natPrime_notMem p h0 (by rw [hb]; exact hne))
  · have e : (((1 : ℕ) : ℚ)) / (((D.host.g 0 * D.host.g 1 : ℕ)) : ℚ) =
        ((((D.host.g 0 * D.host.g 1 : ℕ) : ℤ) : ℚ))⁻¹ := by
      push_cast; field_simp
    rw [e]
    refine key _ fun hm => ?_
    haveI := p.isPrime
    push_cast at hm
    rcases p.isPrime.mem_or_mem hm with hm | hm
    · exact natPrime_notMem p h0 (Ne.symm ha) (by exact_mod_cast hm)
    · exact natPrime_notMem p h1 (Ne.symm hb) (by exact_mod_cast hm)
end Formalism.L2.SG.Pf.PCount
