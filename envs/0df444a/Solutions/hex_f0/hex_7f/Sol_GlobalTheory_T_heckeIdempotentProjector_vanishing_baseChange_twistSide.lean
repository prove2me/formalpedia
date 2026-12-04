-- Prove2me | solution 1 for GlobalTheory.T.heckeIdempotentProjector_vanishing_baseChange_twistSide
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:40:17.937483+00:00
-- url     : https://prove2.me/submissions/3827c734-d89b-41fb-8510-a395f94c6e92

import Mathlib
import Definitions.hex_fd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeIdempotentProjectorVanishingBaseChangeTwist
import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_89.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeIdempotentProjectorVanishingBaseChangeTwistStatement
import Theorems.hex_87.hex_33.Thm_GlobalTheory_HeightCounting_FormsStep_phiKop_eGT_piKop_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S) (i : T.Tw) (j : ℕ) (b : Bool) (k : ℕ) (P : PlE D.host),
    1 ≤ j → j ≤ D.R.m → phiLop D S In j k P * eLop D S j * piLop D S In.θ j = 0 →
    phiKop D T S In i j b k P * eGT D T S In.rho In.chi i j b * piKop D T S In i j b = 0 := by
  first | exact @GlobalTheory.HeightCounting.FormsStep.phiKop_eGT_piKop_eq_zero | (intros; apply GlobalTheory.HeightCounting.FormsStep.phiKop_eGT_piKop_eq_zero <;> all_goals assumption)
