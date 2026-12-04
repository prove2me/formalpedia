-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.stepA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:02.865231+00:00
-- url     : https://prove2.me/submissions/bcd6e95b-1ee0-4936-8628-0a54ecf759dd

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_4f.hex_81.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_oE_mul
import Theorems.hex_de.hex_72.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_embV_sum
import Theorems.hex_fb.hex_3d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_embV_natsmul
import Theorems.hex_ca.hex_e6.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_embV_smulK
import Theorems.hex_2d.hex_b6.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_im_natCast_mul
import Theorems.hex_88.hex_db.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_pn_int
import Theorems.hex_4f.hex_bd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_claimC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (hPsi : InducedCMType D) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {r : ℕ}
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (p n : ℕ) [Fact p.Prime]
    (hI : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt (tor0 D cc δ) (La D (tor0 D cc δ) L L'))
    (hLoc : LocBasis D p (YYl D L L') b)
    (hb : ∀ i, ee D cc δ b i ∈ La D (tor0 D cc δ) L L')
    (lam : Qbar →+* ℂ_[p]) (ε : 𝓞 D.host.K) (hId : IsIdem D lam (2 * n + 2) ε)
    (y : Fin r → Fin (p ^ n))
    (hgood : ∀ i, ∃ k : ℤ, (Hf D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) (ee D cc δ b i)).im = k) :
    ∀ v ∈ La D (tor0 D cc δ) L L', ∃ k : ℤ,
      (Hf D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) v).im = k := by
  set S := imIntSub (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) with hS
  suffices hle : La D (tor0 D cc δ) L L' ≤ S from fun v hv => hle hv
  unfold La
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨w, hw, A, hA, rfl⟩
  have hle2 : lamOf D cc δ ≤ S.comap (smulHom D cc δ A) := by
    unfold lamOf
    apply (AddSubgroup.closure_le _).mpr
    rintro w' ⟨c, hc, rfl⟩
    show (δ * D.host.φ₀ (oE D c)) • embV D (tor0 D cc δ) A ∈ S
    have hvLa : (δ * D.host.φ₀ (oE D c)) • embV D (tor0 D cc δ) A ∈ La D (tor0 D cc δ) L L' :=
      AddSubgroup.subset_closure ⟨δ * D.host.φ₀ (oE D c),
        AddSubgroup.subset_closure ⟨c, hc, rfl⟩, A, hA, rfl⟩
    obtain ⟨k1, hk1⟩ := pn_int hPsi hI hb p n ε y hvLa
    obtain ⟨s, hs, κ, hκ⟩ := hLoc.2.2 A hA
    have hsv : (s : ℂ) • ((δ * D.host.φ₀ (oE D c)) • embV D (tor0 D cc δ) A) =
        ∑ i, D.host.φ₀ (oE D (c * κ i)) • ee D cc δ b i := by
      rw [smul_comm, ← embV_natsmul, hκ, embV_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [embV_smulK hPsi, smul_smul, oE_mul, map_mul]
      unfold ee
      rw [smul_smul]
      congr 1
      ring
    have hsS : (s : ℂ) • ((δ * D.host.φ₀ (oE D c)) • embV D (tor0 D cc δ) A) ∈ S := by
      rw [hsv]
      exact sum_mem fun i _ => claimC hPsi hI hb p n lam ε hId y hgood (c * κ i) i
    obtain ⟨k2, hk2⟩ := hsS
    rw [Hf_smul_right, Complex.conj_natCast, im_natCast_mul] at hk2
    have hcop : IsCoprime (s : ℤ) ((p ^ n : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hs.pow_right n)
    obtain ⟨u, v, huv⟩ := hcop
    have huvR : (u : ℝ) * s + (v : ℝ) * (p : ℝ) ^ n = 1 := by exact_mod_cast huv
    refine ⟨u * k2 + v * k1, ?_⟩
    set x := (Hf D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y)
      ((δ * D.host.φ₀ (oE D c)) • embV D (tor0 D cc δ) A)).im
    calc x = ((u : ℝ) * s + (v : ℝ) * (p : ℝ) ^ n) * x := by rw [huvR, one_mul]
      _ = _ := by push_cast; rw [← hk1, ← hk2]; ring
  exact hle2 hw
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
