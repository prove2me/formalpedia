-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.mem_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:17.197251+00:00
-- url     : https://prove2.me/submissions/0d445dcd-4565-4ebd-b8b6-6e001aba2537

import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_ce.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemCrit
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_Dg_smulS
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_06.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_X_pow
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_91.hex_a3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_exists
import Theorems.hex_39.hex_96.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_lev_q_simple
import Theorems.hex_3f.hex_4e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_trans_d
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (hMC : MemCrit W) (hT : IsCrys PD T.ρ) (c : ZMod n) (ζ₀ : LL)
    (hTr : ∀ ζ : LL, IsPrimitiveRoot ζ PD.p → ∃ δ ∈ W.DelF, ∃ χ : LL, χ ≠ 0 ∧
      (∀ (x : ↥(W.N T)) (hx : W.γD T δ x ∈ W.N T) (k : ℤ),
        W.levN T c ζ ⟨W.γD T δ x, hx⟩ k = χ ^ k • W.levN T c ζ₀ x k) ∧
      (∀ f : LetA O n, W.lev c ζ (W.γA δ f) = PowerSeries.rescale χ (W.lev c ζ₀ f)))
    (u₀ : PowerSeries LL) (hu₀ : W.lev c ζ₀ W.q = X * u₀)
    {w : W.DD T} (hwl : (letE c : LetA O n) • w = w) (hwΔ : ∀ δ ∈ W.DelF, W.γD T δ w = w)
    {K : ℕ} (hK : W.Q ^ K • w ∈ W.N T) {dd : ℤ → T.V ⊗[Qp] BdR} (hdd : ∃ m, LB m dd)
    (he : W.levN T c ζ₀ ⟨W.Q ^ K • w, hK⟩ = smulS ((X * u₀) ^ K) dd)
    (hF : ∀ i : ℤ, dd i ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-i)) : w ∈ W.N T := by
  apply hMC T hT c w K hK hwl
  intro ζ hζ j
  obtain ⟨u, hu, hu0⟩ := lev_q_simple W c ζ hζ
  obtain ⟨m, hm⟩ := W.levN_supp T c ζ ⟨W.Q ^ K • w, hK⟩
  obtain ⟨dz, hdzLB, hdz⟩ := div_exists hm u hu0 K
  obtain ⟨δ, hδ, χ, hχ0, hN', hA'⟩ := hTr ζ hζ
  have htr := trans_d W T hs hR c δ hδ ζ ζ₀ χ hχ0 hN' hA' (hwΔ δ hδ) hK u u₀ hu hu₀ hu0
    ⟨_, hdzLB⟩ hdd hdz.symm he
  have hanti := Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T c 0
  have hDg : Dg (fun a => Formalism.MainNotions.WachCoordinates.FilLev W T c 0 a) 0 dz := by
    intro i
    rw [htr, zero_sub]
    exact (Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-i)).smul_mem _ (hF i)
  rw [← hdz, mul_pow, smulS_mul hdzLB, smulS_X_pow (LB_smulS hdzLB _)]
  have h := Dg_smulS hanti hdzLB hDg (u ^ K) (j - K)
  rw [show (0 : ℤ) - (j - K) = (K : ℤ) - j by ring] at h
  exact h
end Formalism.MainNotions.N.Pv.LocalLengthBound
