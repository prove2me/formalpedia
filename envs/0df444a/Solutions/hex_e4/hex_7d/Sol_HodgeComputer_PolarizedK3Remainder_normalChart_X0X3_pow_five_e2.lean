-- Prove2me | solution 1 for HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @karlmpac
-- created : 2026-12-11T12:36:33.506369+00:00
-- url     : https://prove2.me/submissions/d72704b9-22cd-4272-96c2-1a569007165c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_a2.hex_d8.Def_HodgeComputerPolarizedK3RemainderSymmetry
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Theorems.hex_18.hex_d9.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0X3_pow_five_e2_twist_invariant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option allowUnsafeReducibility true

noncomputable section

open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

-- The ambient dimension of the polarized K3 instance is the literal `5`.
attribute [reducible] HodgeComputer.PolarizedK3Remainder.n

theorem solution :
    let S : AmbientPoly n :=
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6))) ^ (5 : ℕ)
    ∃ (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (∀ j, (W j).IsHomogeneous 11) ∧
      NormalChart.residue F A S W = F * Q := by
  intro S
  obtain ⟨W, Q, hW, _, hres⟩ :=
    HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2_twist_invariant
  exact ⟨W, Q, hW, hres⟩
