-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_purity
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:03:55.189025+00:00
-- url     : https://prove2.me/submissions/7a6655ca-e3b5-43ca-9b0a-5e2185ff9af1

import Definitions.hex_2e.hex_1d.Def_HodgeComputerFPT_GysinBindGlobal_Core
import Definitions.hex_a9.hex_b5.Def_HodgeComputerFPT_PurityThreefoldAPI
import Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3
open scoped TensorProduct

namespace FptGysinBindGlobal

theorem hTK_purity :
    ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q) := by
  have h := FptCech.H_dR_support_vanish_cyclicThreefold
    genericH_isHomogeneous FptCechOmegaLift.genericH_smooth
    F_Z_isHomogeneous G_isHomogeneous F_Z_deg_pos G_deg_pos
    isRelPrime_F_Z_G isRelPrime_genericH_G
    ⟨tkCover4⟩ hU_FG_cov
  rw [FptCech.sTH_genericH_eq_sTK] at h
  exact h

end FptGysinBindGlobal

end

theorem solution :
    FptGysinBindGlobal.GysinBindGlobalPurityBundle where
  hTK_purity := FptGysinBindGlobal.hTK_purity
