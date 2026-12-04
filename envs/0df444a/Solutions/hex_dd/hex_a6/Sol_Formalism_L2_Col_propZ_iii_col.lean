-- Prove2me | solution 1 for Formalism.L2.Col.propZ_iii_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:23.622886+00:00
-- url     : https://prove2.me/submissions/cdf8e184-d549-4159-ae9f-dc02fa475455

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Theorems.hex_4f.hex_e2.Thm_Formalism_L2_Col_kap_succ_k
import Theorems.hex_3f.hex_ba.Thm_Formalism_L2_Col_kap_cast
import Theorems.hex_a4.hex_b9.Thm_Formalism_L2_Col_lamZ_anti
import Theorems.hex_05.hex_76.Thm_Formalism_L2_Col_lamZ_last
import Theorems.hex_9e.hex_3e.Thm_Formalism_L2_Col_colCl_nonempty
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_fa.Thm_Formalism_HermitianLattices_TraceIntegrality_zeta_proposition_third
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
namespace Formalism.L2.Col
theorem _root_.solution : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
    (Ch : Chars X Pr R.m) (hX : X.Ok) (u : Pr.Word) (a b' L eta S : ℝ),
    NumbersC Pr R u C₀ a b' L eta S → WtWin W u C₀ a b' S →
    (colGSD W Ch u 0).OrthMax (colOk W Ch hX u 0) → MaxSlopeSummandWithConstant W Ch u C₀ →
    (Mu0H W Ch hX u).muMax ≤ ZiiiC W u C a b' L S := by
  intro C₀ h0
  obtain ⟨C, hC⟩ := zeta_proposition_third C₀ h0
  refine ⟨C, fun {X Pr R} W Ch hX u a b' L eta S hN hW hM h5 => ?_⟩
  let _ : Fintype (colGSD W Ch u 0).Cl := (colOk W Ch hX u 0).fintypeCl
  have := colCl_nonempty W Ch u
  have hN' : Numbers C₀ a b' L (vC X) (logTC Pr u) (loggC Pr) eta S (kap R + 1) R.m R.t (R.N R.m) := by
    rw [kap_succ_k]; exact hN
  have e : ∀ p : ℝ, p + (kap R : ℝ) + 1 = p + (R.k : ℝ) := fun p => by rw [add_assoc, kap_cast]
  have hl : ∀ τ, |((lamZ W u τ (Fin.last (kap R)) : ℤ) : ℝ)| = |(W.bTop u τ : ℝ)| := fun τ => by
    rw [lamZ_last]; push_cast; exact abs_neg _
  have key := hC X.Tau (colGSD W Ch u 0).Cl W.tops (kap R) R.m R.t (R.N R.m) (lamZ W u)
    (fun τ => (W.aTop u τ : ℝ)) (fun τ => (W.bTop u τ : ℝ)) a b' L (vC X) (logTC Pr u) (loggC Pr) eta S
    (Mu0H W Ch hX u).muMax (fun c => ((colGSD W Ch u 0).valH ((colGSD W Ch u 0).outSec.rep c)).muMax)
    hN' (lamZ_anti W u) hW.top (by simpa only [kap_cast] using hW.top_plus)
    (fun τ hτ => by
      rw [hl, abs_of_nonneg]
      have h1 := (hW.top τ hτ).2.2.1
      have h2 := hN.one_le_b'
      linarith)
    (by simpa only [kap_cast] using hW.oth_plus) (fun τ hτ => by rw [hl]; exact hW.oth_last τ hτ)
    hM (fun c => by simpa only [kap_cast, e, hl] using h5 _)
  simpa only [kap_cast, ZiiiC, Fields.f] using key
end Formalism.L2.Col
