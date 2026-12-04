-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.e3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:11:25.901439+00:00
-- url     : https://prove2.me/submissions/2172a383-9fbc-468c-aadc-22ac5796ff6b

import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Theorems.hex_76.hex_70.Thm_Formalism_L2_PairingIndexBounds_Eq_Iop_smulF
import Theorems.hex_33.hex_fa.Thm_Formalism_L2_PairingIndexBounds_Eq_admissible_of_integral_conj_le
import Theorems.hex_43.hex_46.Thm_Formalism_L2_PairingIndexBounds_Eq_mvTh
import Theorems.hex_e8.hex_40.Thm_Formalism_L2_PairingIndexBounds_Eq_sd0
import Theorems.hex_d1.hex_9a.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_mem_ThSp_of__ab18779107e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (hP : PullIop D B.tor) (hTL : Tr0L D B.tor) (hSm : SmulSD D) (hL : B.LatAll) (hJ : J1 B)
    {N N' : ℕ} (hN : Even N) (hN' : Even N') (h0 : B.ThZeroMem N N') :
    letI := D.host.cmStar
    ∀ (γ : Matrix.unitaryGroup (Fin N) D.host.E) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (X : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), SD D L → SD D X →
    TaylorLogMetric.pull D B.tor (γ : Matrix (Fin N) (Fin N) D.host.E) (1 : Matrix (Fin N') (Fin N') D.host.E) (B.thMoved N N' L X) =
      (∏ τ : D.what₂.Tau, TaylorLogMetric.embT D τ (star (γ : Matrix (Fin N) (Fin N) D.host.E).det)) ^ (N' / 2) •
        B.thMoved N N' (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L) X := by
  letI := D.host.cmStar
  intro γ L X hLs hX
  have e1 : ((1 : Matrix.unitaryGroup (Fin N') D.host.E) : Matrix (Fin N') (Fin N') D.host.E) = 1 := rfl
  have hγL := hSm N L γ hLs
  have hγ0 := hSm N (StandardLatticesGL3.stdL D N) γ (sd0 N)
  have hH := mvTh B hL (admissible_of_integral_conj_le hN hN' (sd0 N) (sd0 N')) (admissible_of_integral_conj_le hN hN' hLs (sd0 N')) h0
  have p1 := (hP N N' L L (StandardLatticesGL3.stdL D N') X γ 1 hN hN' hLs hLs (sd0 N') hX (B.thHalf N N' L)
    (mem_ThSp_of' _ _ _ _ hH)).2
  have p2 := (hP N N' (StandardLatticesGL3.stdL D N) L (StandardLatticesGL3.stdL D N') (StandardLatticesGL3.stdL D N') γ 1 hN hN' (sd0 N) hLs (sd0 N') (sd0 N')
    (B.thZero N N') (mem_ThSp_of' _ _ _ _ h0)).2
  rw [e1, Formalism.BasicNotions.Examples₂.smulLat_one, Formalism.BasicNotions.Examples₂.smulLat_one] at p1
  rw [e1, Formalism.BasicNotions.Examples₂.smulLat_one] at p2
  have j := hJ N N' γ hN hN'
  have t : TaylorLogMetric.Iop D B.tor
      (TaylorLogMetric.La D B.tor (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) (StandardLatticesGL3.stdL D N)) (StandardLatticesGL3.stdL D N'))
      (TaylorLogMetric.La D B.tor (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L) (StandardLatticesGL3.stdL D N'))
      (B.thHalf N N' (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) (StandardLatticesGL3.stdL D N))) =
      B.thHalf N N' (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L) :=
    hTL N N' _ _ hN hN' hγ0 hγL _ (mem_ThSp_of' _ _ _ _ h0)
  show TaylorLogMetric.pull D B.tor _ _ (TaylorLogMetric.Iop D B.tor _ _ (B.thHalf N N' L)) = _ • TaylorLogMetric.Iop D B.tor _ _ (B.thHalf N N' _)
  rw [p1]
  show TaylorLogMetric.Iop D B.tor _ _ (TaylorLogMetric.pull D B.tor _ _ (TaylorLogMetric.Iop D B.tor _ _ (B.thZero N N'))) = _
  rw [p2, j, Iop_smulF, Iop_smulF, t]
end Formalism.L2.PairingIndexBounds.Eq
