-- Prove2me | Theorems.hex_2f.hex_06.Thm_BianchiIX_gaussPrefix_image_measure_ge
-- name    : BianchiIX.gaussPrefix_image_measure_ge
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-04T16:43:55.675094+00:00
-- url     : https://prove2.me/theorems/2f06e14b-a1b8-4b53-851a-285e167a00c0
-- title:
--   Lower image measure bound relative to cylinder length
-- statement:
--   Let $a=(a_j)_{j\geq0}$ be positive integers and write
--   $g_b(x)=1/(b+x)$ and $G_n=g_{a_0}\circ\cdots\circ g_{a_{n-1}}$, with $G_0$ the identity.
--   Define $q_{-1}=0$, $q_0=1$, and $q_{n+1}=a_nq_n+q_{n-1}$. Set
--   $$Q_n(x)=q_n+q_{n-1}x,\qquad L_n(x)=-2\log Q_n(x).$$
--
--   Write $C_n=G_n((0,1))$ and
--   $$\ell_n=\frac1{q_n(q_n+q_{n-1})}.$$
--   Let $\lambda$ denote Lebesgue measure on $\mathbb R$.
--   For every Borel $A\subset(0,1)$,
--   $$\tfrac12\lambda(C_n)\lambda(A)\leq\lambda(G_n(A)).$$
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Statistics/GaussErgodic.lean#L12-L29

import Definitions.hex_14.hex_9e.Def_BianchiIX_Statistics_GaussInverse
import Definitions.hex_be.hex_e5.Def_BianchiIX_Statistics_GaussCoding
import Definitions.hex_28.hex_9d.Def_BianchiIX_Statistics_GaussCylinders
import Definitions.hex_d8.hex_09.Def_BianchiIX_Statistics_GaussDistortion
import Definitions.hex_28.hex_45.Def_BianchiIX_Statistics_GaussDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.Ergodic.Ergodic

open Set Filter MeasureTheory
open scoped ENNReal
open BianchiIX

theorem BianchiIX.gaussPrefix_image_measure_ge (a : ℕ → ℕ+) (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ Ioo (0 : ℝ) 1) :
    (1 / 2 : ℝ≥0∞) * volume (gaussCylinder (digitPrefix a n)) * volume A ≤
      volume (gaussWord (digitPrefix a n) '' A) := by sorry
