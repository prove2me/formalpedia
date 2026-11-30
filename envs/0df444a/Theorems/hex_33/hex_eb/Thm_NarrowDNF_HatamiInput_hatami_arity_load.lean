-- Prove2me | Theorems.hex_33.hex_eb.Thm_NarrowDNF_HatamiInput_hatami_arity_load
-- name    : NarrowDNF.HatamiInput.hatami_arity_load
-- status  : Proved
-- author  : @chenghua.liu
-- created : 2026-11-13T09:02:34.029801+00:00
-- url     : https://prove2.me/theorems/33ebf2f6-4cab-4de2-819b-fae9c8e5e8ea
-- title:
--   Hatami's simultaneous approximation, arity, and load theorem
-- statement:
--   For every $n\in\mathbb N$, $0<p\le1/2$, Boolean $f:\{0,1\}^n\to\{0,1\}$, and $0<a\le1$, set $C=\lceil I_p(f)\rceil$, where $I_p$ is total independent-resampling influence. There exist a local activation family $J$ and Boolean $h$ such that $J$ is increasing, $h$ is constant on the adaptive atoms of $J$, and
--   $$P_p(f\ne h)\le a,\qquad\operatorname{arity}(J)\le\left\lceil1000C/a\right\rceil,\qquad\operatorname{load}_p(J)\le\exp(10^{10}C^2/a^2).$$
--   An adaptive atom records the active coordinates and their actual input values. The theorem provides all approximation and complexity bounds simultaneously, as required by Lemma 2.1.
-- source:
--   https://github.com/liuchliuch/narrow-dnf-lean/blob/eecadd6a5ea0a331d6cf9fd5cb39fc6ec854b372/NarrowDNF/HatamiInput.lean#L237-L259

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_b8.hex_d7.Def_NarrowDNF_ActivationLoad
import Definitions.hex_1b.hex_5c.Def_NarrowDNF_Adaptive
import Definitions.hex_43.hex_e6.Def_NarrowDNF_Certificates
import Definitions.hex_a9.hex_82.Def_NarrowDNF_ConditionalExpectation
import Definitions.hex_d7.hex_49.Def_NarrowDNF_CoordinateShift
import Definitions.hex_30.hex_c4.Def_NarrowDNF_FiberShift
import Definitions.hex_ed.hex_2f.Def_NarrowDNF_Fourier
import Definitions.hex_ca.hex_bf.Def_NarrowDNF_HatamiActivation
import Definitions.hex_71.hex_e0.Def_NarrowDNF_HatamiInput
import Definitions.hex_a1.hex_d0.Def_NarrowDNF_HatamiParameters
import Definitions.hex_15.hex_51.Def_NarrowDNF_HatamiResidual
import Definitions.hex_8a.hex_77.Def_NarrowDNF_Influence
import Definitions.hex_92.hex_a9.Def_NarrowDNF_LoadTransport
import Definitions.hex_47.hex_bc.Def_NarrowDNF_MainStatements
import Definitions.hex_c4.hex_f8.Def_NarrowDNF_ProductMeasure
import Theorems.hex_90.hex_da.Thm_NarrowDNF_Activation_sameAtom_of_active_subset_of_agree
import Theorems.hex_ea.hex_ba.Thm_NarrowDNF_ConditionalExpectation_adaptiveCode_eq_iff
import Theorems.hex_1c.hex_c8.Thm_NarrowDNF_ConditionalExpectation_squaredError_decomposition
import Theorems.hex_9c.hex_50.Thm_NarrowDNF_Fourier_eq_mean_of_variance_le_zero
import Theorems.hex_9e.hex_9b.Thm_NarrowDNF_Fourier_inner_parseval
import Theorems.hex_77.hex_06.Thm_NarrowDNF_Fourier_variance_le_spectralEnergy
import Theorems.hex_31.hex_2f.Thm_NarrowDNF_HatamiActivation_sum_componentTailMass_le
import Theorems.hex_53.hex_c7.Thm_NarrowDNF_HatamiActivation_threshold_load_le
import Theorems.hex_44.hex_bd.Thm_NarrowDNF_HatamiInput_paper_approxTruncated_error_le
import Theorems.hex_45.hex_4d.Thm_NarrowDNF_HatamiInput_paper_truncation_error_le
import Theorems.hex_45.hex_cf.Thm_NarrowDNF_HatamiParameters_loadExpression_le_exp
import Theorems.hex_43.hex_41.Thm_NarrowDNF_ProductMeasure_expectation_split

namespace NarrowDNF
end NarrowDNF

namespace NarrowDNF.Activation
end NarrowDNF.Activation

namespace NarrowDNF.ConditionalExpectation
end NarrowDNF.ConditionalExpectation

namespace NarrowDNF.FiberShift
end NarrowDNF.FiberShift

namespace NarrowDNF.Fourier
end NarrowDNF.Fourier

namespace NarrowDNF.HatamiActivation
end NarrowDNF.HatamiActivation

namespace NarrowDNF.HatamiInput
end NarrowDNF.HatamiInput

namespace NarrowDNF.HatamiParameters
end NarrowDNF.HatamiParameters

namespace NarrowDNF.HatamiResidual
end NarrowDNF.HatamiResidual

namespace NarrowDNF.Influence
end NarrowDNF.Influence

namespace NarrowDNF.ProductMeasure
end NarrowDNF.ProductMeasure
noncomputable section
open scoped BigOperators
open NarrowDNF
open NarrowDNF.HatamiInput
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem NarrowDNF.HatamiInput.hatami_arity_load : NarrowDNF.HatamiArityLoad := by sorry
